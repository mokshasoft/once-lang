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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Recognise.Accumulate._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.Kd
d_Kd_64 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.SV
d_SV_778 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Accumulate.Step
d_Step_856 a0 = ()
data T_Step_856
  = C_word_858 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_build_862 [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
-- Once.LinCore.CoreOpt.Recognise.Accumulate.Accum
d_Accum_864 a0 = ()
data T_Accum_864
  = C_accum_878 (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                Integer T_Step_856
-- Once.LinCore.CoreOpt.Recognise.Accumulate.Accum.first
d_first_872 ::
  T_Accum_864 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_first_872 v0
  = case coe v0 of
      C_accum_878 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Accumulate.Accum.second
d_second_874 :: T_Accum_864 -> Integer
d_second_874 v0
  = case coe v0 of
      C_accum_878 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Accumulate.Accum.between
d_between_876 :: T_Accum_864 -> T_Step_856
d_between_876 v0
  = case coe v0 of
      C_accum_878 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Accumulate.Calls
d_Calls_880 a0 = ()
data T_Calls_880
  = C_none_882 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_one_888 Integer
              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
-- Once.LinCore.CoreOpt.Recognise.Accumulate.pairC
d_pairC_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774) ->
  T_Calls_880 -> T_Calls_880 -> Maybe T_Calls_880
d_pairC_890 ~v0 v1 v2 v3 = du_pairC_890 v1 v2 v3
du_pairC_890 ::
  (MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774) ->
  T_Calls_880 -> T_Calls_880 -> Maybe T_Calls_880
du_pairC_890 v0 v1 v2
  = case coe v1 of
      C_none_882 v3
        -> case coe v2 of
             C_none_882 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_none_882 (coe v0 v3 v4))
             C_one_888 v4 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_one_888 (coe v4) (coe v5) (coe v0 v3 v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_one_888 v3 v4 v5
        -> case coe v2 of
             C_none_882 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe C_one_888 (coe v3) (coe v4) (coe v0 v5 v6))
             C_one_888 v6 v7 v8
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Accumulate.mapC
d_mapC_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774) ->
  T_Calls_880 -> Maybe T_Calls_880
d_mapC_926 ~v0 v1 v2 = du_mapC_926 v1 v2
du_mapC_926 ::
  (MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774) ->
  T_Calls_880 -> Maybe T_Calls_880
du_mapC_926 v0 v1
  = case coe v1 of
      C_none_882 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_none_882 (coe v0 v2))
      C_one_888 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_one_888 (coe v2) (coe v3) (coe v0 v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Accumulate.calls
d_calls_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_Calls_880
d_calls_940 ~v0 v1 v2 = du_calls_940 v1 v2
du_calls_940 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_Calls_880
du_calls_940 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_none_882 (coe v1))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v3 v4
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_calls_940 (coe v0) (coe v3))
                (coe
                   (\ v5 ->
                      coe
                        MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                        (coe du_calls_940 (coe v0) (coe v4))
                        (coe
                           du_pairC_890
                           (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778)
                           (coe v5))))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v3
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_calls_940 (coe v0) (coe v3))
                (coe
                   du_mapC_926
                   (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v3
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_calls_940 (coe v0) (coe v3))
                (coe
                   du_mapC_926
                   (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_none_882 (coe v1))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_none_882 (coe v1))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v3 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880
                   (coe v3))
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                   (coe du_calls_940 (coe v0) (coe v4))
                   (coe
                      du_mapC_926
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792
                         (coe v3))))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v3
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_calls_940 (coe v0) (coe v3))
                (coe
                   du_mapC_926
                   (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'app_830 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   C_one_888 (coe v3) (coe v4)
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                      (coe v0)))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.wordy
d_wordy_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_wordy_990 ~v0 v1 v2 = du_wordy_990 v1 v2
du_wordy_990 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_wordy_990 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v3 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_wordy_990 (coe v0) (coe v3))
                (coe du_wordy_990 (coe v0) (coe v4))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_has_920
                   (coe v0) (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v3 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880
                   (coe v3))
                (coe du_wordy_990 (coe v0) (coe v4))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.allWordy
d_allWordy_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
d_allWordy_1016 ~v0 v1 v2 = du_allWordy_1016 v1 v2
du_allWordy_1016 ::
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
du_allWordy_1016 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_wordy_990 (coe v0) (coe v2))
             (coe du_allWordy_1016 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Accumulate.nodeL
d_nodeL_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_nodeL_1026 ~v0 v1 = du_nodeL_1026 v1
du_nodeL_1026 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_nodeL_1026 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_904
                                 (coe v4))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.stepOf
d_stepOf_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_Step_856
d_stepOf_1032 ~v0 v1 v2 v3 = du_stepOf_1032 v1 v2 v3
du_stepOf_1032 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_Step_856
du_stepOf_1032 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_wordy_990 (coe v0) (coe v2))
              (coe
                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                 (coe C_word_858 (coe v2)))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v4
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v5
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe du_nodeL_1026 (coe v1))
                       (coe
                          (\ v6 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                               (coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_fieldsOf_1194
                                  (coe v6) (coe v5))
                               (coe
                                  (\ v7 ->
                                     coe
                                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                       (coe du_allWordy_1016 (coe v0) (coe v7))
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                          (coe C_build_862 (coe v7)))
                                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.oneWord
d_oneWord_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_oneWord_1050 ~v0 v1 = du_oneWord_1050 v1
du_oneWord_1050 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_oneWord_1050 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                         -> coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_904
                              (coe v4)
                       _ -> coe v1
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.readNode
d_readNode_1058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_Accum_864
d_readNode_1058 ~v0 v1 v2 v3 v4 = du_readNode_1058 v1 v2 v3 v4
du_readNode_1058 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_Accum_864
du_readNode_1058 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'app_830 v5 v6
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_calls_940 (coe v2) (coe v6))
                (coe du_at_1084 (coe v0) (coe v1) (coe v2) (coe v5))
         _ -> coe v4)
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.two
d_two_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Bool
d_two_1074 ~v0 v1 ~v2 ~v3 v4 ~v5 v6 = du_two_1074 v1 v4 v6
du_two_1074 :: [Integer] -> Integer -> Integer -> Bool
du_two_1074 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v0)
         (coe (2 :: Integer)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_has_920
            (coe v0) (coe v1))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_has_920
               (coe v0) (coe v2))
            (coe
               MAlonzo.Code.Data.Bool.Base.d_not_22
               (coe eqInt (coe v1) (coe v2)))))
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.pre
d_pre_1078 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe (Maybe T_Step_856)
d_pre_1078 ~v0 v1 v2 v3 ~v4 ~v5 v6 = du_pre_1078 v1 v2 v3 v6
du_pre_1078 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe (Maybe T_Step_856)
du_pre_1078 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_1000
         (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
         (coe du_stepOf_1032 (coe v0) (coe v1) (coe v3))
         (coe
            (\ v4 ->
               coe
                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)))))
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.at
d_at_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  T_Calls_880 -> Maybe T_Accum_864
d_at_1084 ~v0 v1 v2 v3 v4 ~v5 v6 = du_at_1084 v1 v2 v3 v4 v6
du_at_1084 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer -> Integer -> T_Calls_880 -> Maybe T_Accum_864
du_at_1084 v0 v1 v2 v3 v4
  = case coe v4 of
      C_none_882 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v0)
                   (coe (1 :: Integer)))
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_has_920
                   (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_stepOf_1032 (coe v0) (coe v1) (coe v5))
                (coe
                   (\ v6 ->
                      coe
                        MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                        (coe
                           C_accum_878 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                           (coe v3) (coe v6)))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      C_one_888 v5 v6 v7
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_two_1074 (coe v0) (coe v3) (coe v5))
             (coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe du_pre_1078 (coe v0) (coe v1) (coe v2) (coe v6))
                (coe
                   (\ v8 ->
                      coe
                        MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                        (coe du_stepOf_1032 (coe v0) (coe v1) (coe v7))
                        (coe
                           (\ v9 ->
                              coe
                                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                (coe
                                   C_accum_878
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                                         (coe v8)))
                                   (coe v3) (coe v9)))))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Accumulate.callSV
d_callSV_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_callSV_1108 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω_812 v4 v5 v6 v7 v8 v9 v10
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                (coe v4) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                   (coe v6))
                (coe v7) (coe v8)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownω_2482 (coe v0) (coe v4)
                   (coe v5) (coe v6) (coe v7) (coe v9))
                (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                   (coe v10) (coe v2))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω'7580'_822 v4 v5 v6 v7 v8 v9 v10
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                (coe v4) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                   (coe v6))
                (coe v7) (coe v8) (coe v9)
                (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                   (coe v10) (coe v2))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.callL
d_callL_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_callL_1130 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω_812 v4 v5 v6 v7 v8 v9 v10
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                (coe v2)
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω'7580'_822 v4 v5 v6 v7 v8 v9 v10
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                      (coe v6))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v9)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6))
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))
                (coe v10) (coe v2)
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.applied
d_applied_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_applied_1164 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v4)
            (coe v5) (coe v6))
         (coe v7) (coe v8)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
         (coe v9))
      (coe
         (\ v11 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 d_callL_1130 (coe v0) (coe v11)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                    (coe v10)))
              (coe
                 (\ v12 ->
                    d_callSV_1108
                      (coe v0) (coe v11)
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                         (coe v10))))))
-- Once.LinCore.CoreOpt.Recognise.Accumulate.listOf
d_listOf_1180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_listOf_1180 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_904
                             (coe v4))
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268
                                (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_890
                                   (coe v0) (coe v4) (coe (0 :: Integer))))
                             (coe (1 :: Integer))))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Accumulate.accum?
d_accum'63'_1194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Accum_864
d_accum'63'_1194 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v9 v10 v11 v12
           -> case coe v9 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe
                          MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layerOf_914
                             (coe v0) (coe v6))
                          (coe d_listOf_1180 (coe v0) (coe v6)))
                       (coe
                          (\ v13 ->
                             coe
                               du_read_1212 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                               (coe v11) (coe v12) (coe v5) (coe v7) (coe v13)
                               (coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
                                  (coe v0) (coe v13) (coe (0 :: Integer)))))
                _ -> coe v8
         _ -> coe v8)
-- Once.LinCore.CoreOpt.Recognise.Accumulate._.read
d_read_1212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Accum_864
d_read_1212 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11
  = du_read_1212 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11
du_read_1212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Accum_864
du_read_1212 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_oneWord_1050 (coe v5))
             (coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe
                   d_applied_1164 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v5) (coe v6) (coe v7) (coe v8)
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                      (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                   (coe v12))
                (coe
                   (\ v13 ->
                      coe
                        MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                        (coe
                           d_applied_1164 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                           (coe v5) (coe v6) (coe v7) (coe v8)
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                              (coe v11))
                           (coe v12))
                        (coe
                           (\ v14 ->
                              coe
                                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                (coe
                                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_1000
                                   (coe v12) (coe v13))
                                (coe
                                   du_readNode_1058
                                   (coe
                                      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_890
                                      (coe v0) (coe v9) (coe (0 :: Integer)))
                                   (coe v5) (coe v12) (coe v14))
                                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
