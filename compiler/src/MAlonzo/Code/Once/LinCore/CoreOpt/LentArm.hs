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

module MAlonzo.Code.Once.LinCore.CoreOpt.LentArm where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Lifted
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.LentArm._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.LentArm._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.CoreOpt.LentArm._.Hold
d_Hold_56 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.LentArm._.LF
d_LF_70 a0 = ()
-- Once.LinCore.CoreOpt.LentArm._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.LentArm._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.LentArm._.lentOn
d_lentOn_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool
d_lentOn_302 ~v0 = du_lentOn_302
du_lentOn_302 :: Bool
du_lentOn_302
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.CoreOpt.LentArm._.KEnv
d_KEnv_776 a0 a1 a2 a3 = ()
-- Once.LinCore.CoreOpt.LentArm._.Known
d_Known_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_Known_798 = erased
-- Once.LinCore.CoreOpt.LentArm._.Verdict
d_Verdict_808 a0 = ()
-- Once.LinCore.CoreOpt.LentArm.LAlg
d_LAlg_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LAlg_826 = erased
-- Once.LinCore.CoreOpt.LentArm.lentC
d_lentC_850 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentC_850 ~v0 v1 ~v2 v3 v4 v5 ~v6 v7 v8
  = du_lentC_850 v1 v3 v4 v5 v7 v8
du_lentC_850 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lentC_850 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
         (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v0 v1 v3
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v4))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5)))
-- Once.LinCore.CoreOpt.LentArm.Cand
d_Cand_870 a0 a1 a2 a3 a4 = ()
data T_Cand_870
  = C_cand_892 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
               MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.LentArm.Cand.X
d_X_886 ::
  T_Cand_870 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_X_886 v0
  = case coe v0 of
      C_cand_892 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.Cand.alg
d_alg_888 ::
  T_Cand_870 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_alg_888 v0
  = case coe v0 of
      C_cand_892 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.Cand.prod
d_prod_890 ::
  T_Cand_870 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_prod_890 v0
  = case coe v0 of
      C_cand_892 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.stepS
d_stepS_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Cand_870
d_stepS_904 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7 = du_stepS_904 v4 v6 v7
du_stepS_904 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Cand_870
du_stepS_904 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_cand_892 (coe v0) (coe v3) (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.stepK
d_stepK_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Cand_870
d_stepK_922 v0 v1 v2 ~v3 v4 v5 v6 v7
  = du_stepK_922 v0 v1 v2 v4 v5 v6 v7
du_stepK_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Cand_870
du_stepK_922 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           du_stepS_904 (coe v8) (coe v11)
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.d_sub_1226 (coe v0)
                              (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v2)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v2)))
                                 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v2)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v2)))
                                 (coe v8))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758 (coe v2))
                                 (coe v4))
                              (coe v4)
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_k'8855'_1210
                                 (coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_kid_1180) v10)
                              (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.step
d_step_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Cand_870 -> Maybe T_Cand_870
d_step_942 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_cand_892 v6 v7 v8
        -> coe
             du_stepK_922 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4) (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_known'63'_978 (coe v3)
                (coe v6) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.steps
d_steps_956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer -> T_Cand_870 -> T_Cand_870
d_steps_956 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                d_again_966 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe v6)
                (coe
                   d_step_942 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)))
-- Once.LinCore.CoreOpt.LentArm.again
d_again_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer -> T_Cand_870 -> Maybe T_Cand_870 -> T_Cand_870
d_again_966 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             d_steps_956 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v8)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.candC
d_candC_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Cand_870 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_candC_996 ~v0 ~v1 v2 ~v3 v4 v5 ~v6 v7 = du_candC_996 v2 v4 v5 v7
du_candC_996 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  T_Cand_870 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_candC_996 v0 v1 v2 v3
  = case coe v3 of
      C_cand_892 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                (coe v1))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v0 v4 v2
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v5))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.pickL
d_pickL_1014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickL_1014 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_pickL_1014 v5 v6 v7
du_pickL_1014 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickL_1014 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_forward'45'monoid_874 v3
        -> coe v2
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_general_876 v3
        -> coe v2
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_store'45'map_878 v3
        -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.candVerdict
d_candVerdict_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Cand_870 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_872
d_candVerdict_1046 v0 v1 v2 ~v3 v4 v5 ~v6 v7
  = du_candVerdict_1046 v0 v1 v2 v4 v5 v7
du_candVerdict_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  T_Cand_870 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_872
du_candVerdict_1046 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_cand_892 v6 v7 v8
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.du_foldVerdict_976
             (coe v0) (coe v1) (coe v6) (coe v3) (coe v4) (coe v2)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentArm.lentAt
d_lentAt_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentAt_1074 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10
  = du_lentAt_1074 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10
du_lentAt_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lentAt_1074 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_pickL_1014
      (coe
         du_candVerdict_1046 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6)
         (coe
            d_steps_956 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
            (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)
            (coe C_cand_892 (coe v4) (coe v8) (coe v9))))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
            (coe v5))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v4)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v2 v4 v7
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v8))
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v9))))
      (coe
         du_candC_996 (coe v2) (coe v5) (coe v7)
         (coe
            d_steps_956 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
            (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)
            (coe C_cand_892 (coe v4) (coe v8) (coe v9))))
