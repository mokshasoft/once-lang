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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Recognise.Store._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.Store._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Store._.LF∙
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
-- Once.LinCore.CoreOpt.Recognise.Store._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Store._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.Store._.SV
d_SV_778 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Store.StoreMap
d_StoreMap_836 a0 = ()
data T_StoreMap_836
  = C_walk'45'back_846 Integer
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                       (Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774)
-- Once.LinCore.CoreOpt.Recognise.Store.wordList
d_wordList_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_wordList_848 ~v0 v1 = du_wordList_848 v1
du_wordList_848 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_wordList_848 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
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
                                       -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.pureHT
d_pureHT_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_pureHT_852 ~v0 v1 = du_pureHT_852 v1
du_pureHT_852 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_pureHT_852 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureHT_852 (coe v2)) (coe du_pureHT_852 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880
                   (coe v2))
                (coe du_pureHT_852 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isConst
d_isConst_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isConst_866 ~v0 v1 = du_isConst_866 v1
du_isConst_866 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isConst_866 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isWordT
d_isWordT_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isWordT_870 ~v0 v1 = du_isWordT_870 v1
du_isWordT_870 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isWordT_870 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.scanT
d_scanT_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_scanT_874 ~v0 v1 = du_scanT_874 v1
du_scanT_874 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_scanT_874 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v5
                         -> coe du_wordList_848 (coe v5)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.flatH
d_flatH_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatH_880 ~v0 v1 = du_flatH_880 v1
du_flatH_880 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatH_880 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_flatH_880 (coe v2)) (coe du_flatH_880 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.listHead
d_listHead_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_listHead_890 ~v0 v1 = du_listHead_890 v1
du_listHead_890 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_listHead_890 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v4 v5
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe du_flatH_880 (coe v4))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.headIn
d_headIn_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_headIn_896 ~v0 v1 v2 = du_headIn_896 v1 v2
du_headIn_896 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_headIn_896 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
              (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)
              (coe v1) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                   (coe v1))
                (coe addInt (coe (1 :: Integer)) (coe v1))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe du_headIn_896 (coe v3) (coe v1)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_headIn_896 (coe v4)
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe du_headIn_896 (coe v3) (coe v1))))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_headIn_896 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_headIn_896 (coe v3) (coe v1)))))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.wordOf
d_wordOf_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe T_StoreMap_836
d_wordOf_920 ~v0 v1 v2 v3 = du_wordOf_920 v1 v2 v3
du_wordOf_920 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe T_StoreMap_836
du_wordOf_920 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_isConst_866 (coe v4)) (coe du_pureHT_852 (coe v5)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             C_walk'45'back_846 (coe v2) (coe v4) (coe v5)
                             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Store.scanOf
d_scanOf_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe T_StoreMap_836
d_scanOf_934 ~v0 v1 v2 v3 = du_scanOf_934 v1 v2 v3
du_scanOf_934 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe T_StoreMap_836
du_scanOf_934 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v5 v6
                  -> case coe v6 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v7
                         -> case coe v7 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v8
                                -> case coe v8 of
                                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
                                       -> case coe v1 of
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                                              -> case coe v9 of
                                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v10 v11
                                                     -> case coe v11 of
                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v12
                                                            -> case coe v12 of
                                                                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v13
                                                                   -> case coe v13 of
                                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v14 v15
                                                                          -> case coe v15 of
                                                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v16
                                                                                 -> case coe v16 of
                                                                                      0 -> coe
                                                                                             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                                             (coe
                                                                                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                                                (coe
                                                                                                   du_isConst_866
                                                                                                   (coe
                                                                                                      v5))
                                                                                                (coe
                                                                                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                                                   (coe
                                                                                                      du_pureHT_852
                                                                                                      (coe
                                                                                                         v10))
                                                                                                   (coe
                                                                                                      du_pureHT_852
                                                                                                      (coe
                                                                                                         v14))))
                                                                                             (coe
                                                                                                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                                                (coe
                                                                                                   C_walk'45'back_846
                                                                                                   (coe
                                                                                                      v2)
                                                                                                   (coe
                                                                                                      v5)
                                                                                                   (coe
                                                                                                      v10)
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                                                      (coe
                                                                                                         v14))))
                                                                                             (coe
                                                                                                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                                                                      _ -> coe v3
                                                                               _ -> coe v3
                                                                        _ -> coe v3
                                                                 _ -> coe v3
                                                          _ -> coe v3
                                                   _ -> coe v3
                                            _ -> coe v3
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.Store.rightFold?
d_rightFold'63'_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_StoreMap_836
d_rightFold'63'_960 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe du_listHead_890 (coe v5))
      (coe
         (\ v7 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_isWordT_870 (coe v3))
              (coe
                 du_wordOf_920
                 (coe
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
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
                 (coe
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
                             MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                             (coe du_headIn_896 (coe v7) (coe (2 :: Integer))))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                             (coe (1 :: Integer))))))
                 (coe
                    MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                    (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                       (coe du_headIn_896 (coe v7) (coe (2 :: Integer))))
                    (2 :: Integer)))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
-- Once.LinCore.CoreOpt.Recognise.Store.scan?
d_scan'63'_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_StoreMap_836
d_scan'63'_984 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_wordList_848 (coe v5)) (coe du_scanT_874 (coe v3)))
      (coe
         du_scanOf_934
         (coe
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
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
         (coe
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
                     (coe (2 :: Integer)))
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                        (coe (1 :: Integer)))
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                        (coe (0 :: Integer)))))))
         (coe (1 :: Integer)))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
-- Once.LinCore.CoreOpt.Recognise.Store.storeFold?
d_storeFold'63'_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_StoreMap_836
d_storeFold'63'_1006 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         d_scan'63'_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6))
      (coe
         d_rightFold'63'_960 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6))
