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
d_Arm_772 a0 a1 a2 a3 a4 a5 = ()
data T_Arm_772
  = C_al_784 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_ar_786 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Sd
d_Sd_794 a0 a1 a2 a3 a4 = ()
data T_Sd_794
  = C_sk_806 T_Arm_772 |
    C_ss_816 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 T_Arm_772 T_Arm_772
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Pd
d_Pd_824 a0 a1 a2 a3 a4 = ()
newtype T_Pd_824 = C_pd_838 T_Arm_772
-- Once.LinCore.CoreOpt.KnownTag.armTm
d_armTm_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_772 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_armTm_850 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_armTm_850 v4 v5 v6
du_armTm_850 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_772 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_armTm_850 v0 v1 v2
  = case coe v2 of
      C_al_784 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940) v3
      C_ar_786 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948) v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.sdTm
d_sdTm_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_sdTm_864 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_sdTm_864 v4 v5
du_sdTm_864 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_sdTm_864 v0 v1
  = case coe v1 of
      C_sk_806 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v5 v6
               -> coe du_armTm_850 (coe v5) (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ss_816 v4 v5 v6 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                       (coe v5))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                       (coe du_armTm_850 (coe v9) (coe v10) (coe v6))
                       (coe du_armTm_850 (coe v9) (coe v10) (coe v7)))
                    v8
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterA
d_afterA_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_772 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_772
d_afterA_886 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8
  = du_afterA_886 v4 v7 v8
du_afterA_886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_772 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_772
du_afterA_886 v0 v1 v2
  = case coe v1 of
      C_al_784 v3
        -> coe
             C_al_784
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      C_ar_786 v3
        -> coe
             C_ar_786
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterSd
d_afterSd_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_794 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_794
d_afterSd_906 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_afterSd_906 v4 v6 v7
du_afterSd_906 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_794 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_794
du_afterSd_906 v0 v1 v2
  = case coe v1 of
      C_sk_806 v5
        -> coe C_sk_806 (coe du_afterA_886 (coe v0) (coe v5) (coe v2))
      C_ss_816 v5 v6 v7 v8 v9
        -> coe
             C_ss_816 v5 v6 v7 v8
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v9 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterP
d_afterP_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_824 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_824
d_afterP_930 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7 = du_afterP_930 v4 v6 v7
du_afterP_930 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_824 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_824
du_afterP_930 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             C_pd_838 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_pd_838 (coe du_afterA_886 (coe v0) (coe v7) (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftA
d_liftA_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_772 -> T_Arm_772
d_liftA_948 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_liftA_948 v6
du_liftA_948 :: T_Arm_772 -> T_Arm_772
du_liftA_948 v0
  = case coe v0 of
      C_al_784 v1
        -> coe
             C_al_784
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      C_ar_786 v1
        -> coe
             C_ar_786
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftS
d_liftS_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_794 -> Maybe T_Sd_794
d_liftS_962 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftS_962 v5
du_liftS_962 :: Maybe T_Sd_794 -> Maybe T_Sd_794
du_liftS_962 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_sk_806 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_sk_806 (coe du_liftA_948 (coe v4)))
             C_ss_816 v4 v5 v6 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_ss_816 v4 v5 (coe du_liftA_948 (coe v6))
                       (coe du_liftA_948 (coe v7))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combA
d_combA_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_772 -> T_Arm_772 -> T_Sd_794
d_combA_984 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8
  = du_combA_984 v3 v4 v7 v8
du_combA_984 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_772 -> T_Arm_772 -> T_Sd_794
du_combA_984 v0 v1 v2 v3
  = case coe v2 of
      C_al_784 v4
        -> case coe v3 of
             C_al_784 v5
               -> coe
                    C_sk_806
                    (coe
                       C_al_784
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             C_ar_786 v5
               -> coe
                    C_ss_816 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ar_786 v4
        -> case coe v3 of
             C_al_784 v5
               -> coe
                    C_ss_816 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             C_ar_786 v5
               -> coe
                    C_sk_806
                    (coe
                       C_ar_786
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combS
d_combS_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_794 -> Maybe T_Sd_794 -> Maybe T_Sd_794
d_combS_1012 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7
  = du_combS_1012 v3 v4 v6 v7
du_combS_1012 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_794 -> Maybe T_Sd_794 -> Maybe T_Sd_794
du_combS_1012 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             C_sk_806 v7
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                      -> case coe v8 of
                           C_sk_806 v11
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe du_combA_984 (coe v0) (coe v1) (coe v7) (coe v11))
                           C_ss_816 v11 v12 v13 v14 v15
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_816 v7 v8 v9 v10 v11
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.distA
d_distA_1038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_794 -> Maybe T_Pd_824
d_distA_1038 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_distA_1038 v7 v8
du_distA_1038 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_794 -> Maybe T_Pd_824
du_distA_1038 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             C_sk_806 v5
               -> case coe v5 of
                    C_al_784 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_838
                              (coe
                                 C_al_784
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    C_ar_786 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_838
                              (coe
                                 C_ar_786
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_816 v5 v6 v7 v8 v9
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.fromP
d_fromP_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_824 -> Maybe T_Sd_794
d_fromP_1064 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_fromP_1064 v7
du_fromP_1064 :: Maybe T_Pd_824 -> Maybe T_Sd_794
du_fromP_1064 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_pd_838 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_sk_806 v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.DistV
d_DistV_1076 a0 a1 a2 a3 a4 a5 = ()
data T_DistV_1076 = C_dv_1088 | C_nv_1096
-- Once.LinCore.CoreOpt.KnownTag.distV
d_distV_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1076
d_distV_1108 ~v0 ~v1 ~v2 v3 v4 v5 = du_distV_1108 v3 v4 v5
du_distV_1108 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1076
du_distV_1108 v0 v1 v2
  = let v3 = coe C_nv_1096 in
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
                                              -> coe C_dv_1088
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.sd?
d_sd'63'_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Sd_794
d_sd'63'_1120 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_sdComp_1146 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                (coe v12)
                (coe
                   d_sd'63'_1120 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe du_distV_1108 (coe v8) (coe v4) (coe v11))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_806
                          (coe
                             C_al_784 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_806
                          (coe
                             C_ar_786 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> coe
                       du_combS_1012 (coe v13) (coe v14)
                       (coe
                          d_sd'63'_1120 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4)
                          (coe v11))
                       (coe
                          d_sd'63'_1120 (coe v0) (coe v1) (coe v2) (coe v14) (coe v4)
                          (coe v12))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
           -> coe
                du_liftS_962
                (coe
                   d_sd'63'_1120 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v10))
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.pd?
d_pd'63'_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_824
d_pd'63'_1130 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_afterP_930 (coe v8)
                (coe
                   d_pd'63'_1130 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> coe
                              du_distA_1038 (coe v12)
                              (coe
                                 d_sd'63'_1120 (coe v0) (coe v1) (coe v2) (coe v15) (coe v17)
                                 (coe v13))
                       _ -> coe v6
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.sdComp
d_sdComp_1146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_794 -> T_DistV_1076 -> Maybe T_Sd_794
d_sdComp_1146 v0 v1 v2 v3 v4 ~v5 ~v6 v7 v8 v9
  = du_sdComp_1146 v0 v1 v2 v3 v4 v7 v8 v9
du_sdComp_1146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_794 -> T_DistV_1076 -> Maybe T_Sd_794
du_sdComp_1146 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe du_afterSd_906 (coe v4) (coe v8) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v7 of
             C_dv_1088
               -> coe
                    du_fromP_1064
                    (coe
                       d_pd'63'_1130 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5))
             C_nv_1096 -> coe v6
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.pick
d_pick_1196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_772 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pick_1196 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_pick_1196 v4 v5 v7 v8 v9
du_pick_1196 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_772 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pick_1196 v0 v1 v2 v3 v4
  = case coe v4 of
      C_al_784 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v2 v5
      C_ar_786 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1 v3 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.foldTm
d_foldTm_1222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_foldTm_1222 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_foldTm_1222 v4 v5 v7 v8 v9
du_foldTm_1222 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_foldTm_1222 v0 v1 v2 v3 v4
  = case coe v4 of
      C_sk_806 v7
        -> coe du_pick_1196 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
      C_ss_816 v7 v8 v9 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v7)
                (coe v8))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                (coe du_pick_1196 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9))
                (coe du_pick_1196 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)))
             v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.caseK
d_caseK_1258 ::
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
  Maybe T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_caseK_1258 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_caseK_1258 v4 v5 v7 v8 v9 v10
du_caseK_1258 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_caseK_1258 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe du_foldTm_1222 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v0)
                (coe v1))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v2 v3) v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CaseV
d_CaseV_1282 a0 a1 a2 a3 a4 a5 = ()
data T_CaseV_1282 = C_cv_1298 | C_ncv_1306
-- Once.LinCore.CoreOpt.KnownTag.caseV
d_caseV_1318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1282
d_caseV_1318 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_caseV_1318 v3 v5
du_caseV_1318 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1282
du_caseV_1318 v0 v1
  = let v2 = coe C_ncv_1306 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
                  -> coe C_cv_1298
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.KnownTag.liftCaseK
d_liftCaseK_1344 ::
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
  Maybe T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftCaseK_1344 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_liftCaseK_1344 v4 v5 v7 v8 v9 v10
du_liftCaseK_1344 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_794 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftCaseK_1344 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_foldTm_1222 (coe v0) (coe v1)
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
d_liftK_1374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1282 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftK_1374 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_liftK_1374 v0 v1 v2 v3 v4 v6 v7 v8
du_liftK_1374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1282 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftK_1374 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_cv_1298
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           du_liftCaseK_1344 (coe v13) (coe v14) (coe v19) (coe v20) (coe v6)
                           (coe
                              d_sd'63'_1120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ncv_1306
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CompV
d_CompV_1394 a0 a1 a2 a3 a4 a5 = ()
data T_CompV_1394
  = C_cv'45'lamω_1412 | C_cv'45'case_1424 | C_cv'45'lift_1432 |
    C_cv'45'other_1440
-- Once.LinCore.CoreOpt.KnownTag.compV
d_compV_1452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1394
d_compV_1452 ~v0 ~v1 ~v2 v3 v4 v5 = du_compV_1452 v3 v4 v5
du_compV_1452 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1394
du_compV_1452 v0 v1 v2
  = let v3 = coe C_cv'45'other_1440 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe C_cv'45'case_1424
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
           -> coe C_cv'45'lift_1432
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe C_cv'45'lamω_1412
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.ktC
d_ktC_1480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1394 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktC_1480 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_ktC_1480 v0 v1 v2 v3 v4 v6 v7 v8
du_ktC_1480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1394 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ktC_1480 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_cv'45'lamω_1412
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v19 v20
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v19 v20) v6
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'case_1424
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           du_caseK_1258 (coe v13) (coe v14) (coe v19) (coe v20) (coe v6)
                           (coe
                              d_sd'63'_1120 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'lift_1432
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
               -> coe
                    du_liftK_1374 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v14) (coe v6) (coe du_caseV_1318 (coe v4) (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'other_1440
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.ktIter
d_ktIter_1516 ::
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
d_ktIter_1516 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ktIter_1516 v5 v6 v7 v8
du_ktIter_1516 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ktIter_1516 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.kt
d_kt_1540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_kt_1540 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v7 v10 v11
        -> coe
             du_ktC_1480 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
             (coe
                d_kt_1540 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_kt_1540 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
             (coe
                du_compV_1452 (coe v7) (coe v4)
                (coe
                   d_kt_1540 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_kt_1540
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_kt_1540
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_kt_1540 (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_kt_1540 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12 v13
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v2 v11 v12
                    (d_kt_1540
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
                           (d_kt_1540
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
             (d_kt_1540
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_kt_1540 (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_kt_1540 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_kt_1540 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_kt_1540 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_kt_1540
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v10)
                          (coe v2))
                       (coe v3) (coe v4) (coe v9))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v9 v10
        -> coe
             du_ktIter_1516 (coe v9) (coe v10)
             (coe
                d_kt_1540 (coe v0) (coe v1) (coe v2) (coe v3)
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
                   d_kt_1540 (coe v0) (coe v1) (coe v2) (coe v3)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                      (coe v3))
                   (coe v9)))
      _ -> coe v5
