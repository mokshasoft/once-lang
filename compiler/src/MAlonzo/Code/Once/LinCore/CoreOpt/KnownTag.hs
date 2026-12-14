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

module MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.KnownTag._.Blk
d_Blk_32 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt.KnownTag._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.KnownTag._.Gd
d_Gd_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_52 = erased
-- Once.LinCore.CoreOpt.KnownTag._.Hold
d_Hold_56 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.KnownTag._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.KnownTag._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.KnownTag.Arm
d_Arm_778 a0 a1 a2 a3 a4 a5 = ()
data T_Arm_778
  = C_al_790 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_ar_792 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Sd
d_Sd_800 a0 a1 a2 a3 a4 = ()
data T_Sd_800
  = C_sk_812 T_Arm_778 |
    C_ss_822 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 T_Arm_778 T_Arm_778
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Pd
d_Pd_830 a0 a1 a2 a3 a4 = ()
newtype T_Pd_830 = C_pd_844 T_Arm_778
-- Once.LinCore.CoreOpt.KnownTag.armTm
d_armTm_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_778 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_armTm_856 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_armTm_856 v4 v5 v6
du_armTm_856 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_778 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_armTm_856 v0 v1 v2
  = case coe v2 of
      C_al_790 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940) v3
      C_ar_792 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948) v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.sdTm
d_sdTm_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_sdTm_870 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_sdTm_870 v4 v5
du_sdTm_870 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_sdTm_870 v0 v1
  = case coe v1 of
      C_sk_812 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v5 v6
               -> coe du_armTm_856 (coe v5) (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ss_822 v4 v5 v6 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                       (coe v5))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                       (coe du_armTm_856 (coe v9) (coe v10) (coe v6))
                       (coe du_armTm_856 (coe v9) (coe v10) (coe v7)))
                    v8
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterA
d_afterA_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_778 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_778
d_afterA_892 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8
  = du_afterA_892 v4 v7 v8
du_afterA_892 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_778 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_778
du_afterA_892 v0 v1 v2
  = case coe v1 of
      C_al_790 v3
        -> coe
             C_al_790
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      C_ar_792 v3
        -> coe
             C_ar_792
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterSd
d_afterSd_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_800 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_800
d_afterSd_912 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_afterSd_912 v4 v6 v7
du_afterSd_912 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_800 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_800
du_afterSd_912 v0 v1 v2
  = case coe v1 of
      C_sk_812 v5
        -> coe C_sk_812 (coe du_afterA_892 (coe v0) (coe v5) (coe v2))
      C_ss_822 v5 v6 v7 v8 v9
        -> coe
             C_ss_822 v5 v6 v7 v8
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v9 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterP
d_afterP_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_830 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_830
d_afterP_936 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7 = du_afterP_936 v4 v6 v7
du_afterP_936 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_830 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_830
du_afterP_936 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             C_pd_844 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_pd_844 (coe du_afterA_892 (coe v0) (coe v7) (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftA
d_liftA_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_778 -> T_Arm_778
d_liftA_954 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_liftA_954 v6
du_liftA_954 :: T_Arm_778 -> T_Arm_778
du_liftA_954 v0
  = case coe v0 of
      C_al_790 v1
        -> coe
             C_al_790
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      C_ar_792 v1
        -> coe
             C_ar_792
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftS
d_liftS_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_800 -> Maybe T_Sd_800
d_liftS_968 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftS_968 v5
du_liftS_968 :: Maybe T_Sd_800 -> Maybe T_Sd_800
du_liftS_968 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_sk_812 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_sk_812 (coe du_liftA_954 (coe v4)))
             C_ss_822 v4 v5 v6 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_ss_822 v4 v5 (coe du_liftA_954 (coe v6))
                       (coe du_liftA_954 (coe v7))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combA
d_combA_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_778 -> T_Arm_778 -> T_Sd_800
d_combA_990 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8
  = du_combA_990 v3 v4 v7 v8
du_combA_990 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_778 -> T_Arm_778 -> T_Sd_800
du_combA_990 v0 v1 v2 v3
  = case coe v2 of
      C_al_790 v4
        -> case coe v3 of
             C_al_790 v5
               -> coe
                    C_sk_812
                    (coe
                       C_al_790
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             C_ar_792 v5
               -> coe
                    C_ss_822 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ar_792 v4
        -> case coe v3 of
             C_al_790 v5
               -> coe
                    C_ss_822 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             C_ar_792 v5
               -> coe
                    C_sk_812
                    (coe
                       C_ar_792
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combS
d_combS_1018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_800 -> Maybe T_Sd_800 -> Maybe T_Sd_800
d_combS_1018 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7
  = du_combS_1018 v3 v4 v6 v7
du_combS_1018 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_800 -> Maybe T_Sd_800 -> Maybe T_Sd_800
du_combS_1018 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             C_sk_812 v7
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                      -> case coe v8 of
                           C_sk_812 v11
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe du_combA_990 (coe v0) (coe v1) (coe v7) (coe v11))
                           C_ss_822 v11 v12 v13 v14 v15
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_822 v7 v8 v9 v10 v11
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.distA
d_distA_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> Maybe T_Pd_830
d_distA_1044 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_distA_1044 v7 v8
du_distA_1044 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> Maybe T_Pd_830
du_distA_1044 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             C_sk_812 v5
               -> case coe v5 of
                    C_al_790 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_844
                              (coe
                                 C_al_790
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    C_ar_792 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_844
                              (coe
                                 C_ar_792
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_822 v5 v6 v7 v8 v9
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.fromP
d_fromP_1070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_830 -> Maybe T_Sd_800
d_fromP_1070 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_fromP_1070 v7
du_fromP_1070 :: Maybe T_Pd_830 -> Maybe T_Sd_800
du_fromP_1070 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_pd_844 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_sk_812 v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.DistV
d_DistV_1082 a0 a1 a2 a3 a4 a5 = ()
data T_DistV_1082 = C_dv_1094 | C_nv_1102
-- Once.LinCore.CoreOpt.KnownTag.distV
d_distV_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1082
d_distV_1114 ~v0 ~v1 ~v2 v3 v4 v5 = du_distV_1114 v3 v4 v5
du_distV_1114 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1082
du_distV_1114 v0 v1 v2
  = let v3 = coe C_nv_1102 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v9 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
                                -> case coe v12 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                                       -> case coe v13 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                                              -> coe C_dv_1094
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.sd?
d_sd'63'_1126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Sd_800
d_sd'63'_1126 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_sdComp_1152 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                (coe v12)
                (coe
                   d_sd'63'_1126 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe du_distV_1114 (coe v8) (coe v4) (coe v11))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_812
                          (coe
                             C_al_790 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_812
                          (coe
                             C_ar_792 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> coe
                       du_combS_1018 (coe v13) (coe v14)
                       (coe
                          d_sd'63'_1126 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4)
                          (coe v11))
                       (coe
                          d_sd'63'_1126 (coe v0) (coe v1) (coe v2) (coe v14) (coe v4)
                          (coe v12))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
           -> coe
                du_liftS_968
                (coe
                   d_sd'63'_1126 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v10))
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.pd?
d_pd'63'_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_830
d_pd'63'_1136 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_afterP_936 (coe v8)
                (coe
                   d_pd'63'_1136 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> coe
                              du_distA_1044 (coe v12)
                              (coe
                                 d_sd'63'_1126 (coe v0) (coe v1) (coe v2) (coe v15) (coe v17)
                                 (coe v13))
                       _ -> coe v6
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.sdComp
d_sdComp_1152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> T_DistV_1082 -> Maybe T_Sd_800
d_sdComp_1152 v0 v1 v2 v3 v4 ~v5 ~v6 v7 v8 v9
  = du_sdComp_1152 v0 v1 v2 v3 v4 v7 v8 v9
du_sdComp_1152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> T_DistV_1082 -> Maybe T_Sd_800
du_sdComp_1152 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe du_afterSd_912 (coe v4) (coe v8) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v7 of
             C_dv_1094
               -> coe
                    du_fromP_1070
                    (coe
                       d_pd'63'_1136 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5))
             C_nv_1102 -> coe v6
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.pick
d_pick_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_778 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pick_1202 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_pick_1202 v4 v5 v7 v8 v9
du_pick_1202 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_778 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pick_1202 v0 v1 v2 v3 v4
  = case coe v4 of
      C_al_790 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v2 v5
      C_ar_792 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1 v3 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.foldTm
d_foldTm_1228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_foldTm_1228 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_foldTm_1228 v4 v5 v7 v8 v9
du_foldTm_1228 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_foldTm_1228 v0 v1 v2 v3 v4
  = case coe v4 of
      C_sk_812 v7
        -> coe du_pick_1202 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
      C_ss_822 v7 v8 v9 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v7)
                (coe v8))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                (coe du_pick_1202 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9))
                (coe du_pick_1202 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)))
             v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.caseK
d_caseK_1264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_caseK_1264 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_caseK_1264 v4 v5 v7 v8 v9 v10
du_caseK_1264 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_caseK_1264 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe du_foldTm_1228 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v0)
                (coe v1))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v2 v3) v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CaseV
d_CaseV_1288 a0 a1 a2 a3 a4 a5 = ()
data T_CaseV_1288 = C_cv_1304 | C_ncv_1312
-- Once.LinCore.CoreOpt.KnownTag.caseV
d_caseV_1324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1288
d_caseV_1324 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_caseV_1324 v3 v5
du_caseV_1324 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1288
du_caseV_1324 v0 v1
  = let v2 = coe C_ncv_1312 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
                  -> coe C_cv_1304
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.KnownTag.liftCaseK
d_liftCaseK_1350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftCaseK_1350 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_liftCaseK_1350 v4 v5 v7 v8 v9 v10
du_liftCaseK_1350 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_800 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftCaseK_1350 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_foldTm_1228 (coe v0) (coe v1)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v2)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v3)
             (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v0)
                (coe v1))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v2 v3))
             v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftK
d_liftK_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1288 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftK_1380 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_liftK_1380 v0 v1 v2 v3 v4 v6 v7 v8
du_liftK_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1288 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftK_1380 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_cv_1304
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           du_liftCaseK_1350 (coe v13) (coe v14) (coe v19) (coe v20) (coe v6)
                           (coe
                              d_sd'63'_1126 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ncv_1312
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CompV
d_CompV_1400 a0 a1 a2 a3 a4 a5 = ()
data T_CompV_1400
  = C_cv'45'lamω_1418 | C_cv'45'case_1430 | C_cv'45'lift_1438 |
    C_cv'45'evω_1446 | C_cv'45'other_1454
-- Once.LinCore.CoreOpt.KnownTag.compV
d_compV_1466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1400
d_compV_1466 ~v0 ~v1 ~v2 v3 v4 v5 = du_compV_1466 v3 v4 v5
du_compV_1466 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1400
du_compV_1466 v0 v1 v2
  = let v3 = coe C_cv'45'other_1454 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe C_cv'45'case_1430
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
           -> coe C_cv'45'lift_1438
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe C_cv'45'lamω_1418
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v10 v11 v12 v13
                         -> coe C_cv'45'evω_1446
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.ktC
d_ktC_1494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1400 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktC_1494 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      C_cv'45'lamω_1418
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v20 v21
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v20 v21) v7
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'case_1430
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v20 v21
                      -> coe
                           du_caseK_1264 (coe v14) (coe v15) (coe v20) (coe v21) (coe v7)
                           (coe
                              d_sd'63'_1126 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'lift_1438
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v15
               -> coe
                    du_liftK_1380 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v15) (coe v7) (coe du_caseV_1324 (coe v4) (coe v15))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'evω_1446
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> case coe v12 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_evK_1270 (coe v3)
                           (coe v15) (coe v16) (coe v5) (coe v7)
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_bq'63'_1220
                              (coe v3)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v15)
                                    (coe v16) (coe v5))
                                 (coe v16))
                              (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'other_1454
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v6 v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.ktIter
d_ktIter_1532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktIter_1532 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ktIter_1532 v5 v6 v7 v8
du_ktIter_1532 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ktIter_1532 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.kt
d_kt_1556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_kt_1556 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v7 v10 v11
        -> coe
             d_ktC_1494 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v4)
             (coe
                d_kt_1556 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_kt_1556 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
             (coe
                du_compV_1466 (coe v7) (coe v4)
                (coe
                   d_kt_1556 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_kt_1556
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_kt_1556
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_kt_1556 (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_kt_1556 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12 v13
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v2 v11 v12
                    (d_kt_1556
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v6) (coe v2)
                          (coe v12))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v6)
                             (coe v12))
                          (coe v4))
                       (coe v4) (coe v13))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v10
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                           (d_kt_1556
                              (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                                 (coe v11))
                              (coe v12) (coe v14) (coe v10))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v9
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
             (d_kt_1556
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_kt_1556 (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_kt_1556 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_kt_1556 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_kt_1556 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_kt_1556
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v10)
                          (coe v2))
                       (coe v3) (coe v4) (coe v9))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v9 v10
        -> coe
             du_ktIter_1532 (coe v9) (coe v10)
             (coe
                d_kt_1556 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v9))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_blk'63'_800 (coe v2)
                (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe
                   d_kt_1556 (coe v0) (coe v1) (coe v2) (coe v3)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                      (coe v3))
                   (coe v9)))
      _ -> coe v5
