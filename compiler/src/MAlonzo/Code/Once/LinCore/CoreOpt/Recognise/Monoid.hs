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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Reads
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.Recognise.Monoid._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.Monoid._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Monoid._.LF∙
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
-- Once.LinCore.CoreOpt.Recognise.Monoid._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Monoid._.Sig
d_Sig_104 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Monoid._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.Monoid._.Sig.info
d_info_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Monoid._.Sig.sA
d_sA_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Monoid._.Sig.sB
d_sB_690 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_690 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Monoid._.SV
d_SV_784 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Monoid.MonoidFold
d_MonoidFold_842 a0 = ()
data T_MonoidFold_842
  = C_mfold_852 Integer
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 Bool |
    C_mcase_858 Bool Bool
-- Once.LinCore.CoreOpt.Recognise.Monoid.headBase
d_headBase_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_headBase_860 ~v0 v1 = du_headBase_860 v1
du_headBase_860 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
du_headBase_860 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v4 v5
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v6
                                -> case coe v5 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                       -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v6)
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isInt
d_isInt_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isInt_864 ~v0 v1 = du_isInt_864 v1
du_isInt_864 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isInt_864 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.headOK
d_headOK_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 -> Bool
d_headOK_866 ~v0 v1 v2 = du_headOK_866 v1 v2
du_headOK_866 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 -> Bool
du_headOK_866 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
        -> coe seq (coe v1) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v2
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.constOf
d_constOf_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe Integer
d_constOf_868 ~v0 v1 = du_constOf_868 v1
du_constOf_868 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe Integer
du_constOf_868 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v3 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.genOf
d_genOf_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
d_genOf_872 ~v0 v1 = du_genOf_872 v1
du_genOf_872 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
du_genOf_872 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v2
           -> case coe v2 of
                0 -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18)
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20
                          (coe v3))
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isTail
d_isTail_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isTail_876 ~v0 v1 = du_isTail_876 v1
du_isTail_876 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isTail_876 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v2
           -> case coe v2 of
                1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ | coe geqInt (coe v2) (coe (1 :: Integer)) -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.whenB
d_whenB_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_whenB_880 ~v0 ~v1 v2 v3 = du_whenB_880 v2 v3
du_whenB_880 :: Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_whenB_880 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Monoid.sideOf
d_sideOf_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sideOf_886 ~v0 v1 v2 v3 v4 = du_sideOf_886 v1 v2 v3 v4
du_sideOf_886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sideOf_886 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> if coe v3
             then coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v1)))
             else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.consOf
d_consOf_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consOf_904 ~v0 v1 = du_consOf_904 v1
du_consOf_904 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consOf_904 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v3 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v5 v6
                         -> coe
                              MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                              (coe
                                 du_sideOf_886 (coe v3)
                                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                 (coe du_genOf_872 (coe v5)) (coe du_isTail_876 (coe v6)))
                              (coe
                                 du_sideOf_886 (coe v3)
                                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                 (coe du_genOf_872 (coe v6)) (coe du_isTail_876 (coe v5)))
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.inTable
d_inTable_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inTable_912 ~v0 v1 v2 = du_inTable_912 v1 v2
du_inTable_912 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inTable_912 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_whenB_880
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v2))
                       (coe du_headOK_866 (coe v0) (coe v4)))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.mk
d_mk_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_MonoidFold_842
d_mk_922 ~v0 v1 v2 = du_mk_922 v1 v2
du_mk_922 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_MonoidFold_842
du_mk_922 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe C_mfold_852 (coe v0) (coe v4) (coe v2) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.nilNF
d_nilNF_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilNF_942 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
         (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
-- Once.LinCore.CoreOpt.Recognise.Monoid.consNF
d_consNF_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_consNF_954 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
               (coe (0 :: Integer)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
               (coe (1 :: Integer)))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.readAt
d_readAt_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_MonoidFold_842
d_readAt_972 ~v0 v1 v2 v3 v4 = du_readAt_972 v1 v2 v3 v4
du_readAt_972 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_MonoidFold_842
du_readAt_972 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             du_whenB_880 (coe v1)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780 (coe du_mk_922)
                (coe du_constOf_868 (coe v2))
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                   (coe du_consOf_904 (coe v3)) (coe du_inTable_912 (coe v4))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.opFold?
d_opFold'63'_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_MonoidFold_842
d_opFold'63'_998 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_readAt_972 (coe du_headBase_860 (coe v5))
      (coe du_isInt_864 (coe v3))
      (coe
         d_nilNF_942 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
      (coe
         d_consNF_954 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
-- Once.LinCore.CoreOpt.Recognise.Monoid.isKone
d_isKone_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isKone_1008 ~v0 v1 = du_isKone_1008 v1
du_isKone_1008 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isKone_1008 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isIdf
d_isIdf_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isIdf_1010 ~v0 v1 = du_isIdf_1010 v1
du_isIdf_1010 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isIdf_1010 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBoolF
d_isBoolF_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolF_1012 ~v0 v1 = du_isBoolF_1012 v1
du_isBoolF_1012 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolF_1012 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isKone_1008 (coe v2)) (coe du_isKone_1008 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBoolLayer
d_isBoolLayer_1014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolLayer_1014 ~v0 v1 = du_isBoolLayer_1014 v1
du_isBoolLayer_1014 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolLayer_1014 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isBoolF_1012 (coe v2)) (coe du_isIdf_1010 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBoolList
d_isBoolList_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolList_1016 ~v0 v1 = du_isBoolList_1016 v1
du_isBoolList_1016 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolList_1016 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isKone_1008 (coe v2)) (coe du_isBoolLayer_1014 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isOne
d_isOne_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isOne_1030 ~v0 v1 = du_isOne_1030 v1
du_isOne_1030 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isOne_1030 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBool
d_isBool_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isBool_1032 ~v0 v1 = du_isBool_1032 v1
du_isBool_1032 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isBool_1032 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isOne_1030 (coe v2)) (coe du_isOne_1030 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.tagSV
d_tagSV_1038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_tagSV_1038 ~v0 v1 = du_tagSV_1038 v1
du_tagSV_1038 ::
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_tagSV_1038 v0
  = if coe v0
      then coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
             (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)
      else coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
             (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isTag
d_isTag_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isTag_1040 ~v0 v1 v2 = du_isTag_1040 v1 v2
du_isTag_1040 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isTag_1040 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
                  -> coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v0)
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
                  -> coe v0
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Monoid.tagOf
d_tagOf_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
d_tagOf_1046 ~v0 v1 = du_tagOf_1046 v1
du_tagOf_1046 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
du_tagOf_1046 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         du_whenB_880
         (coe
            du_isTag_1040 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
            (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
      (coe
         du_whenB_880
         (coe
            du_isTag_1040 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.zeroOf
d_zeroOf_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
d_zeroOf_1050 ~v0 v1 v2 = du_zeroOf_1050 v1 v2
du_zeroOf_1050 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
du_zeroOf_1050 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         du_whenB_880
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               du_isTag_1040 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
               (coe v0))
            (coe du_isTail_876 (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
      (coe
         du_whenB_880
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_isTail_876 (coe v0))
            (coe
               du_isTag_1040 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.consAt
d_consAt_1066 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_consAt_1066 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
            (coe du_tagSV_1038 (coe v7))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
               (coe (1 :: Integer)))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseOf
d_caseOf_1078 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_caseOf_1078 ~v0 v1 v2 v3 = du_caseOf_1078 v1 v2 v3
du_caseOf_1078 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_caseOf_1078 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v0)
         (coe du_tagOf_1046))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v1)
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v2)
                 (coe du_zeroOf_1050 (coe v3)))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseFold?
d_caseFold'63'_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_caseFold'63'_1100 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_whenB_880
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isBoolList_1016 (coe v5)) (coe du_isBool_1032 (coe v3)))
      (coe
         du_caseOf_1078
         (coe
            d_nilNF_942 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6))
         (coe
            d_consAt_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
         (coe
            d_consAt_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseM
d_caseM_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_MonoidFold_842
d_caseM_1110 ~v0 v1 = du_caseM_1110 v1
du_caseM_1110 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_MonoidFold_842
du_caseM_1110 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_mcase_858 (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.isNat
d_isNat_1116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isNat_1116 ~v0 v1 = du_isNat_1116 v1
du_isNat_1116 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isNat_1116 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.natNF
d_natNF_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_natNF_1128 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
            (coe (1 :: Integer))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.litOnly
d_litOnly_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litOnly_1138 ~v0 v1 = du_litOnly_1138 v1
du_litOnly_1138 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_litOnly_1138 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v5
                      -> coe
                           du_whenB_880
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v1))
                           (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.natFold?
d_natFold'63'_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_MonoidFold_842
d_natFold'63'_1160 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_whenB_880
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isNat_1116 (coe v5)) (coe du_isInt_864 (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780 (coe du_mk_922)
         (coe
            du_constOf_868
            (coe
               d_nilNF_942 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6)))
         (coe
            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
            (coe
               du_consOf_904
               (coe
                  d_natNF_1128 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v6)))
            (coe du_litOnly_1138)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.monoidFold?
d_monoidFold'63'_1180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_MonoidFold_842
d_monoidFold'63'_1180 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         d_opFold'63'_998 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
         (coe
            d_natFold'63'_1160 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6))
         (coe
            du_caseM_1110
            (coe
               d_caseFold'63'_1100 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe v5) (coe v6))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.Reason
d_Reason_1188 a0 = ()
data T_Reason_1188
  = C_not'45'word'45'list_1190 | C_result'45'not'45'head_1192 |
    C_alg'45'unreadable_1194 | C_nil'45'not'45'constant_1196 |
    C_tail'45'unused_1198 | C_tail'45'twice_1200 | C_not'45'op_1202 |
    C_op'45'not'45'monoid_1204 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 |
    C_case'45'not'45'arm_1206 | C_lent'45'no'45'arm_1208
-- Once.LinCore.CoreOpt.Recognise.Monoid.sameTy
d_sameTy_1210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_sameTy_1210 ~v0 v1 v2 = du_sameTy_1210 v1 v2
du_sameTy_1210 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_sameTy_1210 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v3
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v2
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v3
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v2
                _ -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Recognise.Monoid.shapeWhy
d_shapeWhy_1212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
d_shapeWhy_1212 ~v0 v1 = du_shapeWhy_1212 v1
du_shapeWhy_1212 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
du_shapeWhy_1212 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe C_op'45'not'45'monoid_1204 (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_not'45'op_1202
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.tailWhy
d_tailWhy_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_Reason_1188
d_tailWhy_1216 ~v0 v1 v2 = du_tailWhy_1216 v1 v2
du_tailWhy_1216 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_Reason_1188
du_tailWhy_1216 v0 v1
  = case coe v0 of
      0 -> coe C_tail'45'unused_1198
      1 -> coe
             du_shapeWhy_1212
             (coe
                du_consOf_904
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)))
      _ -> coe C_tail'45'twice_1200
-- Once.LinCore.CoreOpt.Recognise.Monoid.isLit
d_isLit_1224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isLit_1224 ~v0 v1 = du_isLit_1224 v1
du_isLit_1224 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isLit_1224 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.nilWhy
d_nilWhy_1226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_Reason_1188
d_nilWhy_1226 ~v0 v1 v2 v3 = du_nilWhy_1226 v1 v2 v3
du_nilWhy_1226 ::
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_Reason_1188
du_nilWhy_1226 v0 v1 v2
  = if coe v0
      then coe du_tailWhy_1216 (coe v1) (coe v2)
      else coe C_nil'45'not'45'constant_1196
-- Once.LinCore.CoreOpt.Recognise.Monoid.headWhy
d_headWhy_1236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
d_headWhy_1236 ~v0 v1 v2 v3 v4 = du_headWhy_1236 v1 v2 v3 v4
du_headWhy_1236 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
du_headWhy_1236 v0 v1 v2 v3
  = if coe v0
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_nilWhy_1226 (coe du_isLit_1224 (coe v1)) (coe v5) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      else (case coe v3 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                -> case coe v4 of
                     0 -> coe
                            du_nilWhy_1226 (coe du_isLit_1224 (coe v1)) (coe v5) (coe v2)
                     _ -> coe C_result'45'not'45'head_1192
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Recognise.Monoid.readWhy
d_readWhy_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
d_readWhy_1254 ~v0 v1 v2 v3 = du_readWhy_1254 v1 v2 v3
du_readWhy_1254 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
du_readWhy_1254 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> coe du_headWhy_1236 (coe v0) (coe v3) (coe v5) (coe v6)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe C_alg'45'unreadable_1194
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_alg'45'unreadable_1194
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.listWhy
d_listWhy_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_Reason_1188
d_listWhy_1270 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_readWhy_1254 (coe du_sameTy_1210 (coe v5) (coe v2)) (coe v3)
             (coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v4)
                (coe
                   (\ v6 ->
                      coe
                        MAlonzo.Code.Data.Maybe.Base.du_map_64
                        (\ v7 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v7)))
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Reads.d_reads_138 v0
                           (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618) v6
                           (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_not'45'word'45'list_1190
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.armsWhy
d_armsWhy_1290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> T_Reason_1188
d_armsWhy_1290 ~v0 v1 v2 = du_armsWhy_1290 v1 v2
du_armsWhy_1290 :: Integer -> Integer -> T_Reason_1188
du_armsWhy_1290 v0 v1
  = case coe v0 of
      0 -> case coe v1 of
             0 -> coe C_tail'45'unused_1198
             1 -> coe C_case'45'not'45'arm_1206
             _ -> coe C_tail'45'twice_1200
      1 -> case coe v1 of
             0 -> coe C_case'45'not'45'arm_1206
             1 -> coe C_case'45'not'45'arm_1206
             _ -> coe C_tail'45'twice_1200
      _ -> coe C_tail'45'twice_1200
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseNilWhy
d_caseNilWhy_1294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Integer -> Integer -> T_Reason_1188
d_caseNilWhy_1294 ~v0 v1 v2 v3 = du_caseNilWhy_1294 v1 v2 v3
du_caseNilWhy_1294 :: Bool -> Integer -> Integer -> T_Reason_1188
du_caseNilWhy_1294 v0 v1 v2
  = if coe v0
      then coe du_armsWhy_1290 (coe v1) (coe v2)
      else coe C_nil'45'not'45'constant_1196
-- Once.LinCore.CoreOpt.Recognise.Monoid.withTail
d_withTail_1304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_withTail_1304 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v1)
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_map_64
              (\ v3 ->
                 coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Reads.d_reads_138 v0
                 (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618) v2
                 (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.isTagAny
d_isTagAny_1312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isTagAny_1312 ~v0 v1 = du_isTagAny_1312 v1
du_isTagAny_1312 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isTagAny_1312 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         du_isTag_1040 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe v0))
      (coe
         du_isTag_1040 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe v0))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseReadWhy
d_caseReadWhy_1316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
d_caseReadWhy_1316 ~v0 v1 v2 v3 = du_caseReadWhy_1316 v1 v2 v3
du_caseReadWhy_1316 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1188
du_caseReadWhy_1316 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v2 of
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                             -> case coe v7 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                    -> coe
                                         du_caseNilWhy_1294 (coe du_isTagAny_1312 (coe v3)) (coe v6)
                                         (coe v9)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                             -> coe C_alg'45'unreadable_1194
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe C_alg'45'unreadable_1194
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_alg'45'unreadable_1194
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.boolWhy
d_boolWhy_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_Reason_1188
d_boolWhy_1328 v0 v1 v2 v3 v4
  = if coe v1
      then coe
             du_caseReadWhy_1316 (coe v2)
             (coe d_withTail_1304 (coe v0) (coe v3))
             (coe d_withTail_1304 (coe v0) (coe v4))
      else coe C_result'45'not'45'head_1192
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseWhy
d_caseWhy_1352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_1188
d_caseWhy_1352 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_boolWhy_1328 (coe v0) (coe du_isBool_1032 (coe v3))
      (coe
         d_nilNF_942 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
      (coe
         d_consAt_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe
         d_consAt_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
-- Once.LinCore.CoreOpt.Recognise.Monoid.whyAt
d_whyAt_1372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_1188
d_whyAt_1372 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v4
      then coe
             d_caseWhy_1352 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe v6) (coe v7)
      else coe
             d_listWhy_1270 (coe v0) (coe du_headBase_860 (coe v6)) (coe v3)
             (coe
                d_nilNF_942 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
                (coe v7))
             (coe
                d_consNF_954 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
                (coe v7))
-- Once.LinCore.CoreOpt.Recognise.Monoid.monoidWhy
d_monoidWhy_1398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_1188
d_monoidWhy_1398 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_whyAt_1372 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_isBoolList_1016 (coe v5)) (coe v4) (coe v5) (coe v6)
