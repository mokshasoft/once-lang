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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Integer.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.Recognise.Verdict._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.Hold
d_Hold_58 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.LF∙
d_LF'8729'_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_74 ~v0 = du_LF'8729'_74
du_LF'8729'_74 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_74
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.CoreOpt.Recognise.Verdict._.Sig
d_Sig_104 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.algE
d_algE_114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_algE_114 ~v0 = du_algE_114
du_algE_114 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_algE_114 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 v0 v1 v4
-- Once.LinCore.CoreOpt.Recognise.Verdict._.algF
d_algF_116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_algF_116 ~v0 = du_algF_116
du_algF_116 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_algF_116 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 v0 v4
-- Once.LinCore.CoreOpt.Recognise.Verdict._.Sig.info
d_info_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Verdict._.Sig.sA
d_sA_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Verdict._.Sig.sB
d_sB_680 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_680 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Verdict._.SV
d_SV_768 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.sumFold?
d_sumFold'63'_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sumFold'63'_780 ~v0 = du_sumFold'63'_780
du_sumFold'63'_780 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sumFold'63'_780 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_sumFold'63'_1588 v1 v2
      v3 v4
-- Once.LinCore.CoreOpt.Recognise.Verdict.Reason
d_Reason_808 a0 = ()
data T_Reason_808
  = C_not'45'int'45'list_810 | C_result'45'not'45'int_812 |
    C_alg'45'unreadable_814 | C_nil'45'not'45'constant_816 |
    C_not'45'add_818 | C_lent'45'no'45'arm_820
-- Once.LinCore.CoreOpt.Recognise.Verdict.Verdict
d_Verdict_822 a0 = ()
data T_Verdict_822
  = C_forward'45'monoid_824 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_general_826 T_Reason_808
-- Once.LinCore.CoreOpt.Recognise.Verdict.unless
d_unless_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> T_Reason_808 -> T_Reason_808 -> T_Reason_808
d_unless_828 ~v0 v1 v2 v3 = du_unless_828 v1 v2 v3
du_unless_828 ::
  Bool -> T_Reason_808 -> T_Reason_808 -> T_Reason_808
du_unless_828 v0 v1 v2 = if coe v0 then coe v2 else coe v1
-- Once.LinCore.CoreOpt.Recognise.Verdict.nilWhy
d_nilWhy_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  T_Reason_808 -> T_Reason_808
d_nilWhy_838 ~v0 v1 v2 = du_nilWhy_838 v1 v2
du_nilWhy_838 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  T_Reason_808 -> T_Reason_808
du_nilWhy_838 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             du_constWhy_850
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_constOf_1552 (coe v0))
             (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_alg'45'unreadable_814
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict._.constWhy
d_constWhy_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  T_Reason_808 -> Maybe Integer -> T_Reason_808 -> T_Reason_808
d_constWhy_850 ~v0 ~v1 ~v2 v3 v4 = du_constWhy_850 v3 v4
du_constWhy_850 :: Maybe Integer -> T_Reason_808 -> T_Reason_808
du_constWhy_850 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v1
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_nil'45'not'45'constant_816
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.consWhy
d_consWhy_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  T_Reason_808
d_consWhy_856 ~v0 v1 = du_consWhy_856 v1
du_consWhy_856 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  T_Reason_808
du_consWhy_856 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe C_not'45'add_818
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_alg'45'unreadable_814
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.sumWhy
d_sumWhy_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_808
d_sumWhy_866 ~v0 ~v1 v2 v3 v4 v5 = du_sumWhy_866 v2 v3 v4 v5
du_sumWhy_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_808
du_sumWhy_866 v0 v1 v2 v3
  = coe
      du_unless_828
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isIntList_1548
         (coe v2))
      (coe C_not'45'int'45'list_810)
      (coe
         du_unless_828
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isInt_1550 (coe v1))
         (coe C_result'45'not'45'int_812)
         (coe
            du_nilWhy_838
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_sev_1370 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v2)
                  (coe v1))
               (coe v1) (coe v3)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_envOf_1346 (coe v0))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'inl_1336
                  (coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'unit_1332)))
            (coe
               du_consWhy_856
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_sev_1370 (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v2)
                     (coe v1))
                  (coe v1) (coe v3)
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_envOf_1346 (coe v0))
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'inr_1338
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'pair_1334
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'var_1340
                           (coe (0 :: Integer)))
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'var_1340
                           (coe (1 :: Integer)))))))))
-- Once.LinCore.CoreOpt.Recognise.Verdict.sumVerdict
d_sumVerdict_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Reason_808 -> T_Verdict_822
d_sumVerdict_876 ~v0 v1 v2 = du_sumVerdict_876 v1 v2
du_sumVerdict_876 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Reason_808 -> T_Verdict_822
du_sumVerdict_876 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe C_forward'45'monoid_824 (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_general_826 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.foldVerdict
d_foldVerdict_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Verdict_822
d_foldVerdict_898 ~v0 ~v1 v2 ~v3 ~v4 v5 ~v6 v7 v8 v9
  = du_foldVerdict_898 v2 v5 v7 v8 v9
du_foldVerdict_898 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Verdict_822
du_foldVerdict_898 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
        -> coe
             du_sumVerdict_876
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_sumFold'63'_1588
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v2) (coe v0)
                   (coe v3))
                (coe v1) (coe v2) (coe v4))
             (coe
                du_sumWhy_866
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v2) (coe v0)
                   (coe v3))
                (coe v1) (coe v2) (coe v4))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
        -> coe C_general_826 (coe C_lent'45'no'45'arm_820)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.verdict-sum
d_verdict'45'sum_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_verdict'45'sum_928 = erased
-- Once.LinCore.CoreOpt.Recognise.Verdict._.go
d_go_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_946 = erased
-- Once.LinCore.CoreOpt.Recognise.Verdict.showReason
d_showReason_950 ::
  T_Reason_808 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showReason_950 v0
  = case coe v0 of
      C_not'45'int'45'list_810
        -> coe ("not a list of Int" :: Data.Text.Text)
      C_result'45'not'45'int_812
        -> coe ("result not the head's type" :: Data.Text.Text)
      C_alg'45'unreadable_814
        -> coe ("algebra not readable" :: Data.Text.Text)
      C_nil'45'not'45'constant_816
        -> coe ("nil not a constant" :: Data.Text.Text)
      C_not'45'add_818
        -> coe ("not an add of the head and the tail" :: Data.Text.Text)
      C_lent'45'no'45'arm_820
        -> coe ("lent fold: no lent arm" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.showVerdict
d_showVerdict_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Verdict_822 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showVerdict_952 ~v0 v1 = du_showVerdict_952 v1
du_showVerdict_952 ::
  T_Verdict_822 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showVerdict_952 v0
  = case coe v0 of
      C_forward'45'monoid_824 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    seq (coe v3)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       ("forward-monoid(+" :: Data.Text.Text)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (coe du_nilPart_964 (coe v2)) (")" :: Data.Text.Text)))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_general_826 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("general(" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showReason_950 (coe v1)) (")" :: Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict._.nilPart
d_nilPart_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool -> Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nilPart_964 ~v0 ~v1 ~v2 ~v3 v4 = du_nilPart_964 v4
du_nilPart_964 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nilPart_964 v0
  = let v1
          = coe
              MAlonzo.Code.Data.String.Base.d__'43''43'__20
              (", nil=" :: Data.Text.Text)
              (MAlonzo.Code.Data.Integer.Show.d_show_6 (coe v0)) in
    coe
      (case coe v0 of
         0 -> coe ("" :: Data.Text.Text)
         _ | coe geqInt (coe v0) (coe (0 :: Integer)) -> coe v1
         _ -> coe v1)
