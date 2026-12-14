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
d_Ev_768 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.CoreOpt.KnownTag.Arm
d_Arm_798 a0 a1 a2 a3 a4 a5 = ()
data T_Arm_798
  = C_al_810 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_ar_812 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Sd
d_Sd_820 a0 a1 a2 a3 a4 = ()
data T_Sd_820
  = C_sk_832 T_Arm_798 |
    C_ss_842 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 T_Arm_798 T_Arm_798
             MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownTag.Pd
d_Pd_850 a0 a1 a2 a3 a4 = ()
newtype T_Pd_850 = C_pd_864 T_Arm_798
-- Once.LinCore.CoreOpt.KnownTag.armTm
d_armTm_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_798 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_armTm_876 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_armTm_876 v4 v5 v6
du_armTm_876 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_798 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_armTm_876 v0 v1 v2
  = case coe v2 of
      C_al_810 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940) v3
      C_ar_812 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948) v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.sdTm
d_sdTm_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_sdTm_890 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_sdTm_890 v4 v5
du_sdTm_890 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_sdTm_890 v0 v1
  = case coe v1 of
      C_sk_832 v4
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v5 v6
               -> coe du_armTm_876 (coe v5) (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ss_842 v4 v5 v6 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                       (coe v5))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                       (coe du_armTm_876 (coe v9) (coe v10) (coe v6))
                       (coe du_armTm_876 (coe v9) (coe v10) (coe v7)))
                    v8
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterA
d_afterA_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_798 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_798
d_afterA_912 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8
  = du_afterA_912 v4 v7 v8
du_afterA_912 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_798 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Arm_798
du_afterA_912 v0 v1 v2
  = case coe v1 of
      C_al_810 v3
        -> coe
             C_al_810
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      C_ar_812 v3
        -> coe
             C_ar_812
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v3 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterSd
d_afterSd_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_820 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_820
d_afterSd_932 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_afterSd_932 v4 v6 v7
du_afterSd_932 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Sd_820 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Sd_820
du_afterSd_932 v0 v1 v2
  = case coe v1 of
      C_sk_832 v5
        -> coe C_sk_832 (coe du_afterA_912 (coe v0) (coe v5) (coe v2))
      C_ss_842 v5 v6 v7 v8 v9
        -> coe
             C_ss_842 v5 v6 v7 v8
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v9 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.afterP
d_afterP_956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_850 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_850
d_afterP_956 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7 = du_afterP_956 v4 v6 v7
du_afterP_956 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_850 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_850
du_afterP_956 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             C_pd_864 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_pd_864 (coe du_afterA_912 (coe v0) (coe v7) (coe v2)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftA
d_liftA_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_798 -> T_Arm_798
d_liftA_974 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_liftA_974 v6
du_liftA_974 :: T_Arm_798 -> T_Arm_798
du_liftA_974 v0
  = case coe v0 of
      C_al_810 v1
        -> coe
             C_al_810
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      C_ar_812 v1
        -> coe
             C_ar_812
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.liftS
d_liftS_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_820 -> Maybe T_Sd_820
d_liftS_988 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftS_988 v5
du_liftS_988 :: Maybe T_Sd_820 -> Maybe T_Sd_820
du_liftS_988 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_sk_832 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_sk_832 (coe du_liftA_974 (coe v4)))
             C_ss_842 v4 v5 v6 v7 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_ss_842 v4 v5 (coe du_liftA_974 (coe v6))
                       (coe du_liftA_974 (coe v7))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combA
d_combA_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_798 -> T_Arm_798 -> T_Sd_820
d_combA_1010 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8
  = du_combA_1010 v3 v4 v7 v8
du_combA_1010 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Arm_798 -> T_Arm_798 -> T_Sd_820
du_combA_1010 v0 v1 v2 v3
  = case coe v2 of
      C_al_810 v4
        -> case coe v3 of
             C_al_810 v5
               -> coe
                    C_sk_832
                    (coe
                       C_al_810
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             C_ar_812 v5
               -> coe
                    C_ss_842 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ar_812 v4
        -> case coe v3 of
             C_al_810 v5
               -> coe
                    C_ss_842 v0 v1 v2 v3
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
             C_ar_812 v5
               -> coe
                    C_sk_832
                    (coe
                       C_ar_812
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.combS
d_combS_1038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_820 -> Maybe T_Sd_820 -> Maybe T_Sd_820
d_combS_1038 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7
  = du_combS_1038 v3 v4 v6 v7
du_combS_1038 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Sd_820 -> Maybe T_Sd_820 -> Maybe T_Sd_820
du_combS_1038 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             C_sk_832 v7
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                      -> case coe v8 of
                           C_sk_832 v11
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe du_combA_1010 (coe v0) (coe v1) (coe v7) (coe v11))
                           C_ss_842 v11 v12 v13 v14 v15
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_842 v7 v8 v9 v10 v11
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.distA
d_distA_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_820 -> Maybe T_Pd_850
d_distA_1064 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_distA_1064 v7 v8
du_distA_1064 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_820 -> Maybe T_Pd_850
du_distA_1064 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             C_sk_832 v5
               -> case coe v5 of
                    C_al_810 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_864
                              (coe
                                 C_al_810
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    C_ar_812 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              C_pd_864
                              (coe
                                 C_ar_812
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v0 v6)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_ss_842 v5 v6 v7 v8 v9
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.fromP
d_fromP_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe T_Pd_850 -> Maybe T_Sd_820
d_fromP_1090 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_fromP_1090 v7
du_fromP_1090 :: Maybe T_Pd_850 -> Maybe T_Sd_820
du_fromP_1090 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_pd_864 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_sk_832 v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.DistV
d_DistV_1102 a0 a1 a2 a3 a4 a5 = ()
data T_DistV_1102 = C_dv_1114 | C_nv_1122
-- Once.LinCore.CoreOpt.KnownTag.distV
d_distV_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1102
d_distV_1134 ~v0 ~v1 ~v2 v3 v4 v5 = du_distV_1134 v3 v4 v5
du_distV_1134 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DistV_1102
du_distV_1134 v0 v1 v2
  = let v3 = coe C_nv_1122 in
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
                                              -> coe C_dv_1114
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.sd?
d_sd'63'_1146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Sd_820
d_sd'63'_1146 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_sdComp_1172 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                (coe v12)
                (coe
                   d_sd'63'_1146 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe du_distV_1134 (coe v8) (coe v4) (coe v11))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_832
                          (coe
                             C_al_810 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          C_sk_832
                          (coe
                             C_ar_812 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> coe
                       du_combS_1038 (coe v13) (coe v14)
                       (coe
                          d_sd'63'_1146 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4)
                          (coe v11))
                       (coe
                          d_sd'63'_1146 (coe v0) (coe v1) (coe v2) (coe v14) (coe v4)
                          (coe v12))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
           -> coe
                du_liftS_988
                (coe
                   d_sd'63'_1146 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v10))
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.pd?
d_pd'63'_1156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pd_850
d_pd'63'_1156 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                du_afterP_956 (coe v8)
                (coe
                   d_pd'63'_1156 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> coe
                              du_distA_1064 (coe v12)
                              (coe
                                 d_sd'63'_1146 (coe v0) (coe v1) (coe v2) (coe v15) (coe v17)
                                 (coe v13))
                       _ -> coe v6
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.CoreOpt.KnownTag.sdComp
d_sdComp_1172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_820 -> T_DistV_1102 -> Maybe T_Sd_820
d_sdComp_1172 v0 v1 v2 v3 v4 ~v5 ~v6 v7 v8 v9
  = du_sdComp_1172 v0 v1 v2 v3 v4 v7 v8 v9
du_sdComp_1172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_820 -> T_DistV_1102 -> Maybe T_Sd_820
du_sdComp_1172 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe du_afterSd_932 (coe v4) (coe v8) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v7 of
             C_dv_1114
               -> coe
                    du_fromP_1090
                    (coe
                       d_pd'63'_1156 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5))
             C_nv_1122 -> coe v6
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.pick
d_pick_1222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_798 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pick_1222 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_pick_1222 v4 v5 v7 v8 v9
du_pick_1222 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Arm_798 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pick_1222 v0 v1 v2 v3 v4
  = case coe v4 of
      C_al_810 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v2 v5
      C_ar_812 v5
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1 v3 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.foldTm
d_foldTm_1248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_foldTm_1248 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9
  = du_foldTm_1248 v4 v5 v7 v8 v9
du_foldTm_1248 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_foldTm_1248 v0 v1 v2 v3 v4
  = case coe v4 of
      C_sk_832 v7
        -> coe du_pick_1222 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
      C_ss_842 v7 v8 v9 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v7)
                (coe v8))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                (coe du_pick_1222 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9))
                (coe du_pick_1222 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)))
             v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.caseK
d_caseK_1284 ::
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
  Maybe T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_caseK_1284 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_caseK_1284 v4 v5 v7 v8 v9 v10
du_caseK_1284 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_caseK_1284 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe du_foldTm_1248 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v0)
                (coe v1))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v2 v3) v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CaseV
d_CaseV_1308 a0 a1 a2 a3 a4 a5 = ()
data T_CaseV_1308 = C_cv_1324 | C_ncv_1332
-- Once.LinCore.CoreOpt.KnownTag.caseV
d_caseV_1344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1308
d_caseV_1344 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_caseV_1344 v3 v5
du_caseV_1344 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CaseV_1308
du_caseV_1344 v0 v1
  = let v2 = coe C_ncv_1332 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
                  -> coe C_cv_1324
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.KnownTag.liftCaseK
d_liftCaseK_1370 ::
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
  Maybe T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftCaseK_1370 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_liftCaseK_1370 v4 v5 v7 v8 v9 v10
du_liftCaseK_1370 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Sd_820 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftCaseK_1370 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_foldTm_1248 (coe v0) (coe v1)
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
d_liftK_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1308 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_liftK_1400 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_liftK_1400 v0 v1 v2 v3 v4 v6 v7 v8
du_liftK_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CaseV_1308 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_liftK_1400 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_cv_1324
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           du_liftCaseK_1370 (coe v13) (coe v14) (coe v19) (coe v20) (coe v6)
                           (coe
                              d_sd'63'_1146 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ncv_1332
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.CompV
d_CompV_1420 a0 a1 a2 a3 a4 a5 = ()
data T_CompV_1420
  = C_cv'45'lamω_1438 | C_cv'45'case_1450 | C_cv'45'lift_1458 |
    C_cv'45'other_1466
-- Once.LinCore.CoreOpt.KnownTag.compV
d_compV_1478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1420
d_compV_1478 ~v0 ~v1 ~v2 v3 v4 v5 = du_compV_1478 v3 v4 v5
du_compV_1478 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CompV_1420
du_compV_1478 v0 v1 v2
  = let v3 = coe C_cv'45'other_1466 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe C_cv'45'case_1450
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
           -> coe C_cv'45'lift_1458
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe C_cv'45'lamω_1438
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownTag.ktT
d_ktT_1506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1420 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktT_1506 v0 v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_ktT_1506 v0 v1 v2 v3 v4 v6 v7 v8
du_ktT_1506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1420 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ktT_1506 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_cv'45'lamω_1438
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v19 v20
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v19 v20) v6
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'case_1450
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           du_caseK_1284 (coe v13) (coe v14) (coe v19) (coe v20) (coe v6)
                           (coe
                              d_sd'63'_1146 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'lift_1458
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
               -> coe
                    du_liftK_1400 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v14) (coe v6) (coe du_caseV_1344 (coe v4) (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_cv'45'other_1466
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.ktE
d_ktE_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1420 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.T_Ev_2302 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktE_1544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_betaE_2378
             (coe v3) (coe v4) (coe v5)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_lv'45'id_2268)
             (coe v6) (coe v7) (coe v10)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_ktT_1506 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe v7) (coe v8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.ktC
d_ktC_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CompV_1420 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ktC_1574 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      d_ktE_1544 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.AccLoop.du_accAt_2688 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_at'45'call_892)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_lv'45'id_2268)
         (coe v6) (coe v7))
-- Once.LinCore.CoreOpt.KnownTag._.At
d_At_1577 a0 = ()
-- Once.LinCore.CoreOpt.KnownTag._.Lv
d_Lv_1579 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.KnownTag.ktIter
d_ktIter_1594 ::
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
d_ktIter_1594 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ktIter_1594 v5 v6 v7 v8
du_ktIter_1594 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ktIter_1594 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownTag.kt
d_kt_1618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_kt_1618 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v7 v10 v11
        -> coe
             d_ktC_1574 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v4)
             (coe
                d_kt_1618 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_kt_1618 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
             (coe
                du_compV_1478 (coe v7) (coe v4)
                (coe
                   d_kt_1618 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_kt_1618
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_kt_1618
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_kt_1618 (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_kt_1618 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12 v13
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v2 v11 v12
                    (d_kt_1618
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
                           (d_kt_1618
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
             (d_kt_1618
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_kt_1618 (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_kt_1618 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_kt_1618 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_kt_1618 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_kt_1618
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v10)
                          (coe v2))
                       (coe v3) (coe v4) (coe v9))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v9 v10
        -> coe
             du_ktIter_1594 (coe v9) (coe v10)
             (coe
                d_kt_1618 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v9))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_blk'63'_804 (coe v2)
                (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe
                   d_kt_1618 (coe v0) (coe v1) (coe v2) (coe v3)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                      (coe v3))
                   (coe v9)))
      _ -> coe v5
