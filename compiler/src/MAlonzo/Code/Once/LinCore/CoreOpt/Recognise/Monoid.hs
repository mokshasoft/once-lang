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
d_info_670 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_670 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Monoid._.Sig.sA
d_sA_672 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_672 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Monoid._.Sig.sB
d_sB_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.Monoid._.SV
d_SV_768 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Monoid.MonoidFold
d_MonoidFold_822 a0 = ()
data T_MonoidFold_822
  = C_mfold_832 Integer
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 Bool |
    C_mcase_838 Bool Bool
-- Once.LinCore.CoreOpt.Recognise.Monoid.headBase
d_headBase_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_headBase_840 ~v0 v1 = du_headBase_840 v1
du_headBase_840 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
du_headBase_840 v0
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
d_isInt_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isInt_844 ~v0 v1 = du_isInt_844 v1
du_isInt_844 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isInt_844 v0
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
d_headOK_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 -> Bool
d_headOK_846 ~v0 v1 v2 = du_headOK_846 v1 v2
du_headOK_846 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 -> Bool
du_headOK_846 v0 v1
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
d_constOf_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe Integer
d_constOf_848 ~v0 v1 = du_constOf_848 v1
du_constOf_848 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe Integer
du_constOf_848 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_772 v3 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.genOf
d_genOf_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
d_genOf_852 ~v0 v1 = du_genOf_852 v1
du_genOf_852 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
du_genOf_852 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768 v2
           -> case coe v2 of
                0 -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18)
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_772 v2 v3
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
d_isTail_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_isTail_856 ~v0 v1 = du_isTail_856 v1
du_isTail_856 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_isTail_856 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768 v2
           -> case coe v2 of
                1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ | coe geqInt (coe v2) (coe (1 :: Integer)) -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.whenB
d_whenB_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_whenB_860 ~v0 ~v1 v2 v3 = du_whenB_860 v2 v3
du_whenB_860 :: Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_whenB_860 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Monoid.sideOf
d_sideOf_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sideOf_866 ~v0 v1 v2 v3 v4 = du_sideOf_866 v1 v2 v3 v4
du_sideOf_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sideOf_866 v0 v1 v2 v3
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
d_consOf_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consOf_884 ~v0 v1 = du_consOf_884 v1
du_consOf_884 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consOf_884 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_774 v3 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762 v5 v6
                         -> coe
                              MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                              (coe
                                 du_sideOf_866 (coe v3)
                                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                 (coe du_genOf_852 (coe v5)) (coe du_isTail_856 (coe v6)))
                              (coe
                                 du_sideOf_866 (coe v3)
                                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                 (coe du_genOf_852 (coe v6)) (coe du_isTail_856 (coe v5)))
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.inTable
d_inTable_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inTable_892 ~v0 v1 v2 = du_inTable_892 v1 v2
du_inTable_892 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inTable_892 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_whenB_860
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1330 (coe v2))
                       (coe du_headOK_846 (coe v0) (coe v4)))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.mk
d_mk_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_MonoidFold_822
d_mk_902 ~v0 v1 v2 = du_mk_902 v1 v2
du_mk_902 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_MonoidFold_822
du_mk_902 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe C_mfold_832 (coe v0) (coe v4) (coe v2) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.nilNF
d_nilNF_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
d_nilNF_922 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1592 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_850 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_764
         (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760))
-- Once.LinCore.CoreOpt.Recognise.Monoid.consNF
d_consNF_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
d_consNF_934 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1592 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_850 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_766
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768
               (coe (0 :: Integer)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768
               (coe (1 :: Integer)))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.readAt
d_readAt_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_MonoidFold_822
d_readAt_952 ~v0 v1 v2 v3 v4 = du_readAt_952 v1 v2 v3 v4
du_readAt_952 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_MonoidFold_822
du_readAt_952 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             du_whenB_860 (coe v1)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_764 (coe du_mk_902)
                (coe du_constOf_848 (coe v2))
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                   (coe du_consOf_884 (coe v3)) (coe du_inTable_892 (coe v4))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.opFold?
d_opFold'63'_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_MonoidFold_822
d_opFold'63'_978 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_readAt_952 (coe du_headBase_840 (coe v5))
      (coe du_isInt_844 (coe v3))
      (coe
         d_nilNF_922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
      (coe
         d_consNF_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
-- Once.LinCore.CoreOpt.Recognise.Monoid.isKone
d_isKone_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isKone_988 ~v0 v1 = du_isKone_988 v1
du_isKone_988 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isKone_988 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isIdf
d_isIdf_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isIdf_990 ~v0 v1 = du_isIdf_990 v1
du_isIdf_990 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isIdf_990 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBoolF
d_isBoolF_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolF_992 ~v0 v1 = du_isBoolF_992 v1
du_isBoolF_992 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolF_992 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isKone_988 (coe v2)) (coe du_isKone_988 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBoolLayer
d_isBoolLayer_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolLayer_994 ~v0 v1 = du_isBoolLayer_994 v1
du_isBoolLayer_994 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolLayer_994 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isBoolF_992 (coe v2)) (coe du_isIdf_990 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBoolList
d_isBoolList_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolList_996 ~v0 v1 = du_isBoolList_996 v1
du_isBoolList_996 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolList_996 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isKone_988 (coe v2)) (coe du_isBoolLayer_994 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isOne
d_isOne_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isOne_1010 ~v0 v1 = du_isOne_1010 v1
du_isOne_1010 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isOne_1010 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isBool
d_isBool_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isBool_1012 ~v0 v1 = du_isBool_1012 v1
du_isBool_1012 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isBool_1012 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_isOne_1010 (coe v2)) (coe du_isOne_1010 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.tagSV
d_tagSV_1018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
d_tagSV_1018 ~v0 v1 = du_tagSV_1018 v1
du_tagSV_1018 ::
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
du_tagSV_1018 v0
  = if coe v0
      then coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_766
             (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760)
      else coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_764
             (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760)
-- Once.LinCore.CoreOpt.Recognise.Monoid.isTag
d_isTag_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_isTag_1020 ~v0 v1 v2 = du_isTag_1020 v1 v2
du_isTag_1020 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_isTag_1020 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_764 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760
                  -> coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v0)
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_766 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760
                  -> coe v0
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Monoid.tagOf
d_tagOf_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Maybe Bool
d_tagOf_1026 ~v0 v1 = du_tagOf_1026 v1
du_tagOf_1026 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Maybe Bool
du_tagOf_1026 v0
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         du_whenB_860
         (coe
            du_isTag_1020 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
            (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
      (coe
         du_whenB_860
         (coe
            du_isTag_1020 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.zeroOf
d_zeroOf_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Maybe Bool
d_zeroOf_1030 ~v0 v1 v2 = du_zeroOf_1030 v1 v2
du_zeroOf_1030 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Maybe Bool
du_zeroOf_1030 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         du_whenB_860
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               du_isTag_1020 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
               (coe v0))
            (coe du_isTail_856 (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
      (coe
         du_whenB_860
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_isTail_856 (coe v0))
            (coe
               du_isTag_1020 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.consAt
d_consAt_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
d_consAt_1046 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1592 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_850 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_766
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762
            (coe du_tagSV_1018 (coe v7))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768
               (coe (1 :: Integer)))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseOf
d_caseOf_1058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_caseOf_1058 ~v0 v1 v2 v3 = du_caseOf_1058 v1 v2 v3
du_caseOf_1058 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_caseOf_1058 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_764
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v0)
         (coe du_tagOf_1026))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v1)
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72 (coe v2)
                 (coe du_zeroOf_1030 (coe v3)))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseFold?
d_caseFold'63'_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_caseFold'63'_1080 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_whenB_860
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isBoolList_996 (coe v5)) (coe du_isBool_1012 (coe v3)))
      (coe
         du_caseOf_1058
         (coe
            d_nilNF_922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6))
         (coe
            d_consAt_1046 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
         (coe
            d_consAt_1046 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseM
d_caseM_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_MonoidFold_822
d_caseM_1090 ~v0 v1 = du_caseM_1090 v1
du_caseM_1090 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_MonoidFold_822
du_caseM_1090 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_mcase_838 (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.isNat
d_isNat_1096 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isNat_1096 ~v0 v1 = du_isNat_1096 v1
du_isNat_1096 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isNat_1096 v0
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
d_natNF_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
d_natNF_1108 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1592 (coe v0)
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
         (coe v3))
      (coe v3) (coe v4) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_850 (coe v2))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_766
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768
            (coe (1 :: Integer))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.litOnly
d_litOnly_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litOnly_1118 ~v0 v1 = du_litOnly_1118 v1
du_litOnly_1118 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_litOnly_1118 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v5
                      -> coe
                           du_whenB_860
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1330 (coe v1))
                           (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.natFold?
d_natFold'63'_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_MonoidFold_822
d_natFold'63'_1140 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_whenB_860
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isNat_1096 (coe v5)) (coe du_isInt_844 (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_764 (coe du_mk_902)
         (coe
            du_constOf_848
            (coe
               d_nilNF_922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6)))
         (coe
            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
            (coe
               du_consOf_884
               (coe
                  d_natNF_1108 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v6)))
            (coe du_litOnly_1118)))
-- Once.LinCore.CoreOpt.Recognise.Monoid.monoidFold?
d_monoidFold'63'_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_MonoidFold_822
d_monoidFold'63'_1160 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         d_opFold'63'_978 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
         (coe
            d_natFold'63'_1140 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6))
         (coe
            du_caseM_1090
            (coe
               d_caseFold'63'_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe v5) (coe v6))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.Reason
d_Reason_1168 a0 = ()
data T_Reason_1168
  = C_not'45'word'45'list_1170 | C_result'45'not'45'head_1172 |
    C_alg'45'unreadable_1174 | C_nil'45'not'45'constant_1176 |
    C_tail'45'unused_1178 | C_tail'45'twice_1180 | C_not'45'op_1182 |
    C_op'45'not'45'monoid_1184 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 |
    C_case'45'not'45'arm_1186 | C_lent'45'no'45'arm_1188
-- Once.LinCore.CoreOpt.Recognise.Monoid.sameTy
d_sameTy_1190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_sameTy_1190 ~v0 v1 v2 = du_sameTy_1190 v1 v2
du_sameTy_1190 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_sameTy_1190 v0 v1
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
d_shapeWhy_1192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
d_shapeWhy_1192 ~v0 v1 = du_shapeWhy_1192 v1
du_shapeWhy_1192 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
du_shapeWhy_1192 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe C_op'45'not'45'monoid_1184 (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_not'45'op_1182
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.tailWhy
d_tailWhy_1196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  T_Reason_1168
d_tailWhy_1196 ~v0 v1 v2 = du_tailWhy_1196 v1 v2
du_tailWhy_1196 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  T_Reason_1168
du_tailWhy_1196 v0 v1
  = case coe v0 of
      0 -> coe C_tail'45'unused_1178
      1 -> coe
             du_shapeWhy_1192
             (coe
                du_consOf_884
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)))
      _ -> coe C_tail'45'twice_1180
-- Once.LinCore.CoreOpt.Recognise.Monoid.isLit
d_isLit_1204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_isLit_1204 ~v0 v1 = du_isLit_1204 v1
du_isLit_1204 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_isLit_1204 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_772 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Monoid.nilWhy
d_nilWhy_1206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  T_Reason_1168
d_nilWhy_1206 ~v0 v1 v2 v3 = du_nilWhy_1206 v1 v2 v3
du_nilWhy_1206 ::
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  T_Reason_1168
du_nilWhy_1206 v0 v1 v2
  = if coe v0
      then coe du_tailWhy_1196 (coe v1) (coe v2)
      else coe C_nil'45'not'45'constant_1176
-- Once.LinCore.CoreOpt.Recognise.Monoid.headWhy
d_headWhy_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
d_headWhy_1216 ~v0 v1 v2 v3 v4 = du_headWhy_1216 v1 v2 v3 v4
du_headWhy_1216 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
du_headWhy_1216 v0 v1 v2 v3
  = if coe v0
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    du_nilWhy_1206 (coe du_isLit_1204 (coe v1)) (coe v5) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      else (case coe v3 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                -> case coe v4 of
                     0 -> coe
                            du_nilWhy_1206 (coe du_isLit_1204 (coe v1)) (coe v5) (coe v2)
                     _ -> coe C_result'45'not'45'head_1172
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Recognise.Monoid.readWhy
d_readWhy_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
d_readWhy_1234 ~v0 v1 v2 v3 = du_readWhy_1234 v1 v2 v3
du_readWhy_1234 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
du_readWhy_1234 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> coe du_headWhy_1216 (coe v0) (coe v3) (coe v5) (coe v6)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe C_alg'45'unreadable_1174
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_alg'45'unreadable_1174
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.listWhy
d_listWhy_1250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  T_Reason_1168
d_listWhy_1250 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_readWhy_1234 (coe du_sameTy_1190 (coe v5) (coe v2)) (coe v3)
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
                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Reads.d_reads_130 v0
                           (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1582) v6
                           (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1582)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_not'45'word'45'list_1170
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.armsWhy
d_armsWhy_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> T_Reason_1168
d_armsWhy_1270 ~v0 v1 v2 = du_armsWhy_1270 v1 v2
du_armsWhy_1270 :: Integer -> Integer -> T_Reason_1168
du_armsWhy_1270 v0 v1
  = case coe v0 of
      0 -> case coe v1 of
             0 -> coe C_tail'45'unused_1178
             1 -> coe C_case'45'not'45'arm_1186
             _ -> coe C_tail'45'twice_1180
      1 -> case coe v1 of
             0 -> coe C_case'45'not'45'arm_1186
             1 -> coe C_case'45'not'45'arm_1186
             _ -> coe C_tail'45'twice_1180
      _ -> coe C_tail'45'twice_1180
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseNilWhy
d_caseNilWhy_1274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Integer -> Integer -> T_Reason_1168
d_caseNilWhy_1274 ~v0 v1 v2 v3 = du_caseNilWhy_1274 v1 v2 v3
du_caseNilWhy_1274 :: Bool -> Integer -> Integer -> T_Reason_1168
du_caseNilWhy_1274 v0 v1 v2
  = if coe v0
      then coe du_armsWhy_1270 (coe v1) (coe v2)
      else coe C_nil'45'not'45'constant_1176
-- Once.LinCore.CoreOpt.Recognise.Monoid.withTail
d_withTail_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_withTail_1284 v0 v1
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
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Reads.d_reads_130 v0
                 (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1582) v2
                 (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1582))))
-- Once.LinCore.CoreOpt.Recognise.Monoid.isTagAny
d_isTagAny_1292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_isTagAny_1292 ~v0 v1 = du_isTagAny_1292 v1
du_isTagAny_1292 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_isTagAny_1292 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         du_isTag_1020 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe v0))
      (coe
         du_isTag_1020 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe v0))
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseReadWhy
d_caseReadWhy_1296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
d_caseReadWhy_1296 ~v0 v1 v2 v3 = du_caseReadWhy_1296 v1 v2 v3
du_caseReadWhy_1296 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Reason_1168
du_caseReadWhy_1296 v0 v1 v2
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
                                         du_caseNilWhy_1274 (coe du_isTagAny_1292 (coe v3)) (coe v6)
                                         (coe v9)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                             -> coe C_alg'45'unreadable_1174
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe C_alg'45'unreadable_1174
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_alg'45'unreadable_1174
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Monoid.boolWhy
d_boolWhy_1308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  T_Reason_1168
d_boolWhy_1308 v0 v1 v2 v3 v4
  = if coe v1
      then coe
             du_caseReadWhy_1296 (coe v2)
             (coe d_withTail_1284 (coe v0) (coe v3))
             (coe d_withTail_1284 (coe v0) (coe v4))
      else coe C_result'45'not'45'head_1172
-- Once.LinCore.CoreOpt.Recognise.Monoid.caseWhy
d_caseWhy_1332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_1168
d_caseWhy_1332 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_boolWhy_1308 (coe v0) (coe du_isBool_1012 (coe v3))
      (coe
         d_nilNF_922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
      (coe
         d_consAt_1046 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe
         d_consAt_1046 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
-- Once.LinCore.CoreOpt.Recognise.Monoid.whyAt
d_whyAt_1352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_1168
d_whyAt_1352 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v4
      then coe
             d_caseWhy_1332 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe v6) (coe v7)
      else coe
             d_listWhy_1250 (coe v0) (coe du_headBase_840 (coe v6)) (coe v3)
             (coe
                d_nilNF_922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
                (coe v7))
             (coe
                d_consNF_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)
                (coe v7))
-- Once.LinCore.CoreOpt.Recognise.Monoid.monoidWhy
d_monoidWhy_1378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Reason_1168
d_monoidWhy_1378 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_whyAt_1352 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_isBoolList_996 (coe v5)) (coe v4) (coe v5) (coe v6)
