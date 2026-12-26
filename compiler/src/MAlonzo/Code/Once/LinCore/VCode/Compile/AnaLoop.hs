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
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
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
-- Once.LinCore.VCode.Compile.AnaLoop.refsK
d_refsK_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_refsK_540 ~v0 = du_refsK_540
du_refsK_540 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_refsK_540
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_refsK_696
-- Once.LinCore.VCode.Compile.AnaLoop.bodyAt
d_bodyAt_542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_bodyAt_542 ~v0 = du_bodyAt_542
du_bodyAt_542 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_bodyAt_542
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_bodyAt_718
-- Once.LinCore.VCode.Compile.AnaLoop.inR
d_inR_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer -> Bool
d_inR_544 ~v0 v1 v2 v3 = du_inR_544 v1 v2 v3
du_inR_544 :: Integer -> Integer -> Integer -> Bool
du_inR_544 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0) (coe v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v2) (coe v1)))
-- Once.LinCore.VCode.Compile.AnaLoop.mapRi
d_mapRi_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_mapRi_552 ~v0 v1 v2 v3 v4 v5 = du_mapRi_552 v1 v2 v3 v4 v5
du_mapRi_552 ::
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_mapRi_552 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe v4
      (:) v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inR_544 (coe v1) (coe v2) (coe v3)) (coe v0 v3 v5)
                (coe v5))
             (coe
                du_mapRi_552 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.bodiesRi
d_bodiesRi_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_bodiesRi_574 ~v0 v1 v2 v3 v4 = du_bodiesRi_574 v1 v2 v3 v4
du_bodiesRi_574 ::
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_bodiesRi_574 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_inR_544 (coe v0) (coe v1) (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe
                du_bodiesRi_574 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.usesR
d_usesR_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_usesR_592 ~v0 v1 v2 v3 = du_usesR_592 v1 v2 v3
du_usesR_592 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_usesR_592 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_usesK_364)
      (coe
         du_bodiesRi_574 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.AnaLoop.refsR
d_refsR_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_refsR_600 ~v0 v1 v2 v3 = du_refsR_600 v1 v2 v3
du_refsR_600 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
du_refsR_600 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_refsK_540)
         (coe
            du_bodiesRi_574 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2)))
-- Once.LinCore.VCode.Compile.AnaLoop.onBody
d_onBody_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_onBody_608 ~v0 v1 v2 = du_onBody_608 v1 v2
du_onBody_608 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_onBody_608 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))
-- Once.LinCore.VCode.Compile.AnaLoop.litR
d_litR_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_litR_614 ~v0 v1 v2 v3 = du_litR_614 v1 v2 v3
du_litR_614 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_litR_614 v0 v1 v2
  = coe
      du_mapRi_552
      (coe
         (\ v3 ->
            coe
              du_onBody_608
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_litK_626
                 (coe du_usesR_592 (coe v0) (coe v1) (coe v2)))))
      (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.reachR
d_reachR_624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_reachR_624 v0 v1 v2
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
d_deadR_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_deadR_630 v0 v1 v2 v3
  = coe
      du_mapRi_552
      (coe
         (\ v4 v5 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340 v4
                 (d_reachR_624 (coe v0) (coe v1) (coe v3)))
              (coe v5)
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208))))
      (coe v1) (coe v2) (coe (0 :: Integer)) (coe v3)
-- Once.LinCore.VCode.Compile.AnaLoop.disjN
d_disjN_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_disjN_644 ~v0 = du_disjN_644
du_disjN_644 :: [Integer] -> [Integer] -> Bool
du_disjN_644
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_disjN_918
-- Once.LinCore.VCode.Compile.AnaLoop.movesP
d_movesP_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_movesP_646 ~v0 = du_movesP_646
du_movesP_646 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_movesP_646
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_movesP_896
-- Once.LinCore.VCode.Compile.AnaLoop.inlJ
d_inlJ_648 ::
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
d_inlJ_648 ~v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_inlJ_648 v1 v2 v4 v5 v6 v7 v8
du_inlJ_648 ::
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inlJ_648 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_inR_544 (coe v0) (coe v1) (coe v4))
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
                            du_disjN_644
                            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                            v5)))))
             (coe
                du_movesP_646
                (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7)) v5
                (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.inlK
d_inlK_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlK_680 ~v0 v1 v2 v3 v4 v5 v6 = du_inlK_680 v1 v2 v3 v4 v5 v6
du_inlK_680 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inlK_680 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v6)
             (coe
                du_inlK_680 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v6 v7
        -> coe
             du_inlJ_648 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6) (coe v7)
             (coe du_bodyAt_542 v2 v6)
      _ -> coe v5
-- Once.LinCore.VCode.Compile.AnaLoop.targetsR
d_targetsR_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]]
d_targetsR_722 ~v0 v1 v2 v3 = du_targetsR_722 v1 v2 v3
du_targetsR_722 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [[Integer]]
du_targetsR_722 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22 (coe du_refsK_540)
      (coe
         du_bodiesRi_574 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.AnaLoop.inlRound
d_inlRound_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlRound_730 ~v0 v1 v2 v3 = du_inlRound_730 v1 v2 v3
du_inlRound_730 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_inlRound_730 v0 v1 v2
  = coe
      du_mapRi_552
      (coe
         (\ v3 ->
            coe
              du_onBody_608
              (coe
                 du_inlK_680 (coe v0) (coe v1) (coe v2)
                 (coe du_refsR_600 (coe v0) (coe v1) (coe v2)) (coe v3))))
      (coe v0) (coe v1) (coe (0 :: Integer)) (coe v2)
-- Once.LinCore.VCode.Compile.AnaLoop.inlR
d_inlR_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlR_740 v0 v1 v2 v3 v4
  = case coe v1 of
      0 -> coe v4
      _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_inlNext_742 (coe v0) (coe v5) (coe v2) (coe v3) (coe v4)
                (coe
                   du_inlRound_730 (coe v2) (coe v3)
                   (coe d_deadR_630 (coe v0) (coe v2) (coe v3) (coe v4))))
-- Once.LinCore.VCode.Compile.AnaLoop.inlNext
d_inlNext_742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlNext_742 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_eqL_766
         (coe du_targetsR_722 (coe v2) (coe v3) (coe v4))
         (coe du_targetsR_722 (coe v2) (coe v3) (coe v5)))
      (coe v5)
      (coe d_inlR_740 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
-- Once.LinCore.VCode.Compile.AnaLoop.defsK
d_defsK_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_defsK_768 ~v0 = du_defsK_768
du_defsK_768 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_defsK_768
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_defsK_854
-- Once.LinCore.VCode.Compile.AnaLoop.testK
d_testK_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK_770 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_testK_810
      (coe v0)
-- Once.LinCore.VCode.Compile.AnaLoop.nd
d_nd_772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_nd_772 ~v0 v1 = du_nd_772 v1
du_nd_772 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_nd_772 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_length_268 (coe du_defsK_768 v0)
-- Once.LinCore.VCode.Compile.AnaLoop.freshL
d_freshL_776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer]
d_freshL_776 ~v0 v1 v2 = du_freshL_776 v1 v2
du_freshL_776 :: Integer -> [Integer] -> [Integer]
du_freshL_776 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
             (coe
                du_freshL_776 (coe addInt (coe (1 :: Integer)) (coe v0)) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.renDefs
d_renDefs_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_renDefs_786 ~v0 v1 v2 = du_renDefs_786 v1 v2
du_renDefs_786 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_renDefs_786 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renK_560
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_zipσ_592
         (coe du_defsK_768 v1)
         (coe du_freshL_776 (coe v0) (coe du_defsK_768 v1)))
      (coe v1)
-- Once.LinCore.VCode.Compile.AnaLoop.ownR
d_ownR_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_ownR_792 ~v0 v1 v2 = du_ownR_792 v1 v2
du_ownR_792 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_ownR_792 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 eqInt (coe du_countN_366 v2 v0)
                 (coe du_countN_366 v2 (coe du_usesK_364 v1)))))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe du_defsK_768 v1)
-- Once.LinCore.VCode.Compile.AnaLoop.backK
d_backK_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_backK_802 ~v0 v1 v2 v3 v4 = du_backK_802 v1 v2 v3 v4
du_backK_802 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_backK_802 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
             (coe du_backK_802 (coe v0) (coe v1) (coe v2) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe eqInt (coe v4) (coe v0)) (coe du_disjN_644 v1 v5))
             (coe du_movesP_646 v1 v5 v2) (coe v3)
      _ -> coe v3
-- Once.LinCore.VCode.Compile.AnaLoop.rotR
d_rotR_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_rotR_832 v0 v1 v2 v3 v4
  = coe
      d_rotH_834 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_bodyAt_542 v4 v2)
-- Once.LinCore.VCode.Compile.AnaLoop.rotH
d_rotH_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_rotH_834 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   d_testK_770 v0 (4 :: Integer)
                   (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6)))
                (coe
                   du_ownR_792 (coe du_usesR_592 (coe v2) (coe v3) (coe v4))
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))))
             (coe
                du_mapRi_552
                (coe
                   (\ v7 ->
                      coe
                        du_onBody_608
                        (coe
                           du_backK_802 (coe v2)
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v6))
                           (coe
                              du_renDefs_786
                              (coe
                                 addInt
                                 (coe
                                    mulInt (coe v7)
                                    (coe
                                       du_nd_772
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
d_defsM_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [Integer]
d_defsM_864 ~v0 v1 = du_defsM_864 v1
du_defsM_864 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [Integer]
du_defsM_864 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             du_defsK_768
             (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.AnaLoop.anaBlocks
d_anaBlocks_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_anaBlocks_868 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         addInt
         (coe
            mulInt
            (coe
               addInt (coe (1 :: Integer))
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (coe du_defsM_864 (coe du_bodyAt_542 v4 v2))))
         (coe v1))
      (coe
         d_deadR_630 (coe v0) (coe v2) (coe v3)
         (coe
            du_mapRi_552
            (coe
               (\ v5 ->
                  coe
                    du_onBody_608
                    (coe
                       d_inPlaceK_446 (coe v0)
                       (coe
                          du_usesR_592 (coe v2) (coe v3)
                          (coe
                             d_inlR_740 (coe v0)
                             (coe
                                addInt (coe (1 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                             (coe v2) (coe v3)
                             (coe
                                du_litR_614 (coe v2) (coe v3)
                                (coe
                                   d_rotR_832 (coe v0) (coe v1) (coe v2) (coe v3)
                                   (coe
                                      d_inlR_740 (coe v0)
                                      (coe
                                         addInt (coe (1 :: Integer))
                                         (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                                      (coe v2) (coe v3)
                                      (coe du_litR_614 (coe v2) (coe v3) (coe v4))))))))))
            (coe v2) (coe v3) (coe (0 :: Integer))
            (coe
               d_inlR_740 (coe v0)
               (coe
                  addInt (coe (1 :: Integer))
                  (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
               (coe v2) (coe v3)
               (coe
                  du_litR_614 (coe v2) (coe v3)
                  (coe
                     d_rotR_832 (coe v0) (coe v1) (coe v2) (coe v3)
                     (coe
                        d_inlR_740 (coe v0)
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
                        (coe v2) (coe v3)
                        (coe du_litR_614 (coe v2) (coe v3) (coe v4))))))))
