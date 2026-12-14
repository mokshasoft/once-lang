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
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.AccLoop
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
-- Once.LinCore.CoreOpt.KnownTag._.Ev
d_Ev_780 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.CoreOpt.KnownTag.Arm
d_Arm_810 a0 a1 a2 a3 a4 a5 = ()
data T_Arm_810
  = C_al_822 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_ar_824 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Sd
d_Sd_832 a0 a1 a2 a3 a4 = ()
data T_Sd_832
  = C_sk_844 T_Arm_810 |
    C_ss_854 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 T_Arm_810 T_Arm_810
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Pd
d_Pd_862 a0 a1 a2 a3 a4 = ()
newtype T_Pd_862 = C_pd_876 T_Arm_810
-- Once.LinCore.CoreOpt.KnownTag.armTm
d_armTm_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_810 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_armTm_888 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_armTm_888 v4 v5 v6
du_armTm_888 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_810 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_armTm_888 v0 v1 v2
  = case coe v2 of
      C_al_822 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940) v3
      C_ar_824 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948) v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.sdTm
d_sdTm_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_sdTm_902 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_sdTm_902 v4 v5
du_sdTm_902 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_sdTm_902 v0 v1
  = case coe v1 of
      C_sk_844 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v5 v6
               -> coe du_armTm_888 (coe v5) (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ss_854 v4 v5 v6 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                       (coe v5))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                       (coe du_armTm_888 (coe v9) (coe v10) (coe v6))
                       (coe du_armTm_888 (coe v9) (coe v10) (coe v7)))
                    v8
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterA
d_afterA_924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_810 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_810
d_afterA_924 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8
  = du_afterA_924 v4 v7 v8
du_afterA_924 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_810 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_810
du_afterA_924 v0 v1 v2
  = case coe v1 of
      C_al_822 v3
        -> coe
             C_al_822
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      C_ar_824 v3
        -> coe
             C_ar_824
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterSd
d_afterSd_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_832 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_832
d_afterSd_944 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_afterSd_944 v4 v6 v7
du_afterSd_944 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_832 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_832
du_afterSd_944 v0 v1 v2
  = case coe v1 of
      C_sk_844 v5
        -> coe C_sk_844 (coe du_afterA_924 (coe v0) (coe v5) (coe v2))
      C_ss_854 v5 v6 v7 v8 v9
        -> coe
             C_ss_854 v5 v6 v7 v8
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v9 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterP
d_afterP_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_862 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_862
d_afterP_968 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7 = du_afterP_968 v4 v6 v7
du_afterP_968 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_862 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_862
du_afterP_968 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             C_pd_876 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_pd_876 (coe du_afterA_924 (coe v0) (coe v7) (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftA
d_liftA_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_810 -> T_Arm_810
d_liftA_986 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_liftA_986 v6
du_liftA_986 :: T_Arm_810 -> T_Arm_810
du_liftA_986 v0
  = case coe v0 of
      C_al_822 v1
        -> coe
             C_al_822
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      C_ar_824 v1
        -> coe
             C_ar_824
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftS
d_liftS_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_832 -> Maybe T_Sd_832
d_liftS_1000 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftS_1000 v5
du_liftS_1000 :: Maybe T_Sd_832 -> Maybe T_Sd_832
du_liftS_1000 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_sk_844 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_sk_844 (coe du_liftA_986 (coe v4)))
             C_ss_854 v4 v5 v6 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_ss_854 v4 v5 (coe du_liftA_986 (coe v6))
                       (coe du_liftA_986 (coe v7))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combA
d_combA_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_810 -> T_Arm_810 -> T_Sd_832
d_combA_1022 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8
  = du_combA_1022 v3 v4 v7 v8
du_combA_1022 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_810 -> T_Arm_810 -> T_Sd_832
du_combA_1022 v0 v1 v2 v3
  = case coe v2 of
      C_al_822 v4
        -> case coe v3 of
             C_al_822 v5
               -> coe
                    C_sk_844
                    (coe
                       C_al_822
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             C_ar_824 v5
               -> coe
                    C_ss_854 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ar_824 v4
        -> case coe v3 of
             C_al_822 v5
               -> coe
                    C_ss_854 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             C_ar_824 v5
               -> coe
                    C_sk_844
                    (coe
                       C_ar_824
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combS
d_combS_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_832 -> Maybe T_Sd_832 -> Maybe T_Sd_832
d_combS_1050 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7
  = du_combS_1050 v3 v4 v6 v7
du_combS_1050 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_832 -> Maybe T_Sd_832 -> Maybe T_Sd_832
du_combS_1050 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             C_sk_844 v7
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                      -> case coe v8 of
                           C_sk_844 v11
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe du_combA_1022 (coe v0) (coe v1) (coe v7) (coe v11))
                           C_ss_854 v11 v12 v13 v14 v15
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_854 v7 v8 v9 v10 v11
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.distA
d_distA_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_832 -> Maybe T_Pd_862
d_distA_1076 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_distA_1076 v7 v8
du_distA_1076 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_832 -> Maybe T_Pd_862
du_distA_1076 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             C_sk_844 v5
               -> case coe v5 of
                    C_al_822 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_876
                              (coe
                                 C_al_822
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    C_ar_824 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_876
                              (coe
                                 C_ar_824
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_854 v5 v6 v7 v8 v9
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.fromP
d_fromP_1102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_862 -> Maybe T_Sd_832
d_fromP_1102 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_fromP_1102 v7
du_fromP_1102 :: Maybe T_Pd_862 -> Maybe T_Sd_832
du_fromP_1102 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_pd_876 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_sk_844 v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.DistV
d_DistV_1114 a0 a1 a2 a3 a4 a5 = ()
data T_DistV_1114 = C_dv_1126 | C_nv_1134
-- Once.LinCore.CoreOpt.KnownTag.distV
d_distV_1146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1114
d_distV_1146 ~v0 ~v1 ~v2 v3 v4 v5 = du_distV_1146 v3 v4 v5
du_distV_1146 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1114
du_distV_1146 v0 v1 v2
  = let v3 = coe C_nv_1134 in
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
                                              -> coe C_dv_1126
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.sd?
d_sd'63'_1158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Sd_832
d_sd'63'_1158 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_sdComp_1184 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                (coe v12)
                (coe
                   d_sd'63'_1158 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe du_distV_1146 (coe v8) (coe v4) (coe v11))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_844
                          (coe
                             C_al_822 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_844
                          (coe
                             C_ar_824 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> coe
                       du_combS_1050 (coe v13) (coe v14)
                       (coe
                          d_sd'63'_1158 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4)
                          (coe v11))
                       (coe
                          d_sd'63'_1158 (coe v0) (coe v1) (coe v2) (coe v14) (coe v4)
                          (coe v12))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
           -> coe
                du_liftS_1000
                (coe
                   d_sd'63'_1158 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v10))
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.pd?
d_pd'63'_1168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_862
d_pd'63'_1168 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_afterP_968 (coe v8)
                (coe
                   d_pd'63'_1168 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> coe
                              du_distA_1076 (coe v12)
                              (coe
                                 d_sd'63'_1158 (coe v0) (coe v1) (coe v2) (coe v15) (coe v17)
                                 (coe v13))
                       _ -> coe v6
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.sdComp
d_sdComp_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_832 -> T_DistV_1114 -> Maybe T_Sd_832
d_sdComp_1184 v0 v1 v2 v3 v4 ~v5 ~v6 v7 v8 v9
  = du_sdComp_1184 v0 v1 v2 v3 v4 v7 v8 v9
du_sdComp_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_832 -> T_DistV_1114 -> Maybe T_Sd_832
du_sdComp_1184 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe du_afterSd_944 (coe v4) (coe v8) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v7 of
             C_dv_1126
               -> coe
                    du_fromP_1102
                    (coe
                       d_pd'63'_1168 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5))
             C_nv_1134 -> coe v6
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.pick
d_pick_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_810 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pick_1234 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_pick_1234 v4 v5 v7 v8 v9
du_pick_1234 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_810 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pick_1234 v0 v1 v2 v3 v4
  = case coe v4 of
      C_al_822 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v2 v5
      C_ar_824 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1 v3 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.foldTm
d_foldTm_1260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_foldTm_1260 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_foldTm_1260 v4 v5 v7 v8 v9
du_foldTm_1260 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_foldTm_1260 v0 v1 v2 v3 v4
  = case coe v4 of
      C_sk_844 v7
        -> coe du_pick_1234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
      C_ss_854 v7 v8 v9 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v7)
                (coe v8))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                (coe du_pick_1234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9))
                (coe du_pick_1234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)))
             v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.caseK
d_caseK_1296 ::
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
  Maybe T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_caseK_1296 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_caseK_1296 v4 v5 v7 v8 v9 v10
du_caseK_1296 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_caseK_1296 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe du_foldTm_1260 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v0)
                (coe v1))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v2 v3) v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CaseV
d_CaseV_1320 a0 a1 a2 a3 a4 a5 = ()
data T_CaseV_1320 = C_cv_1336 | C_ncv_1344
-- Once.LinCore.CoreOpt.KnownTag.caseV
d_caseV_1356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1320
d_caseV_1356 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_caseV_1356 v3 v5
du_caseV_1356 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1320
du_caseV_1356 v0 v1
  = let v2 = coe C_ncv_1344 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
                  -> coe C_cv_1336
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.KnownTag.liftCaseK
d_liftCaseK_1382 ::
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
  Maybe T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftCaseK_1382 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_liftCaseK_1382 v4 v5 v7 v8 v9 v10
du_liftCaseK_1382 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_832 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftCaseK_1382 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_foldTm_1260 (coe v0) (coe v1)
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
d_liftK_1412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1320 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftK_1412 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_liftK_1412 v0 v1 v2 v3 v4 v6 v7 v8
du_liftK_1412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1320 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftK_1412 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_cv_1336
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           du_liftCaseK_1382 (coe v13) (coe v14) (coe v19) (coe v20) (coe v6)
                           (coe
                              d_sd'63'_1158 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ncv_1344
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CompV
d_CompV_1432 a0 a1 a2 a3 a4 a5 = ()
data T_CompV_1432
  = C_cv'45'lamω_1450 | C_cv'45'case_1462 | C_cv'45'lift_1470 |
    C_cv'45'other_1478
-- Once.LinCore.CoreOpt.KnownTag.compV
d_compV_1490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1432
d_compV_1490 ~v0 ~v1 ~v2 v3 v4 v5 = du_compV_1490 v3 v4 v5
du_compV_1490 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1432
du_compV_1490 v0 v1 v2
  = let v3 = coe C_cv'45'other_1478 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe C_cv'45'case_1462
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
           -> coe C_cv'45'lift_1470
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe C_cv'45'lamω_1450
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.ktT
d_ktT_1518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1432 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktT_1518 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_ktT_1518 v0 v1 v2 v3 v4 v6 v7 v8
du_ktT_1518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1432 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ktT_1518 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_cv'45'lamω_1450
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v19 v20
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v19 v20) v6
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'case_1462
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           du_caseK_1296 (coe v13) (coe v14) (coe v19) (coe v20) (coe v6)
                           (coe
                              d_sd'63'_1158 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'lift_1470
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
               -> coe
                    du_liftK_1412 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v14) (coe v6) (coe du_caseV_1356 (coe v4) (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'other_1478
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.ktE
d_ktE_1556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1432 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.T_Ev_2314 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktE_1556 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_betaE_2390
             (coe v3) (coe v4) (coe v5)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_lv'45'id_2280)
             (coe v6) (coe v7) (coe v10)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_ktT_1518 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe v7) (coe v8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.ktC
d_ktC_1586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1432 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktC_1586 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      d_ktE_1556 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.AccLoop.du_accAt_2754 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_at'45'call_904)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_lv'45'id_2280)
         (coe v6) (coe v7))
-- Once.LinCore.CoreOpt.KnownTag._.At
d_At_1601 a0 = ()
-- Once.LinCore.CoreOpt.KnownTag._.Lv
d_Lv_1603 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.KnownTag.ktIter
d_ktIter_1606 ::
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
d_ktIter_1606 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ktIter_1606 v5 v6 v7 v8
du_ktIter_1606 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ktIter_1606 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.kt
d_kt_1630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_kt_1630 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v7 v10 v11
        -> coe
             d_ktC_1586 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v4)
             (coe
                d_kt_1630 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_kt_1630 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
             (coe
                du_compV_1490 (coe v7) (coe v4)
                (coe
                   d_kt_1630 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_kt_1630
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_kt_1630
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_kt_1630 (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_kt_1630 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12 v13
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v2 v11 v12
                    (d_kt_1630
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
                           (d_kt_1630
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
             (d_kt_1630
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_kt_1630 (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_kt_1630 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_kt_1630 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_kt_1630 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_kt_1630
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v10)
                          (coe v2))
                       (coe v3) (coe v4) (coe v9))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v9 v10
        -> coe
             du_ktIter_1606 (coe v9) (coe v10)
             (coe
                d_kt_1630 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v9))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_blk'63'_918 (coe v2)
                (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe
                   d_kt_1630 (coe v0) (coe v1) (coe v2) (coe v3)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                      (coe v3))
                   (coe v9)))
      _ -> coe v5
