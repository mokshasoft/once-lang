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
  = C_srfold_838 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_srscan_840 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_srfoldW_842 Integer
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
-- Once.LinCore.CoreOpt.Recognise.Store.wordList
d_wordList_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_wordList_844 ~v0 v1 = du_wordList_844 v1
du_wordList_844 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_wordList_844 v0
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
d_pureHT_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_pureHT_848 ~v0 v1 = du_pureHT_848 v1
du_pureHT_848 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_pureHT_848 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureHT_848 (coe v2)) (coe du_pureHT_848 (coe v3))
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
                (coe du_pureHT_848 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isConst
d_isConst_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isConst_862 ~v0 v1 = du_isConst_862 v1
du_isConst_862 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isConst_862 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isWordT
d_isWordT_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isWordT_866 ~v0 v1 = du_isWordT_866 v1
du_isWordT_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isWordT_866 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.rfIf
d_rfIf_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_rfIf_870 ~v0 v1 v2 v3 = du_rfIf_870 v1 v2 v3
du_rfIf_870 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_rfIf_870 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_srfold_838 (coe v1) (coe v2))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.readRF
d_readRF_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_readRF_880 ~v0 v1 v2 = du_readRF_880 v1 v2
du_readRF_880 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_readRF_880 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                  -> coe
                       du_rfIf_870
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_isConst_862 (coe v3)) (coe du_pureHT_848 (coe v4)))
                       (coe v3) (coe v4)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.rfOf
d_rfOf_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_rfOf_890 ~v0 v1 v2 v3 = du_rfOf_890 v1 v2 v3
du_rfOf_890 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_rfOf_890 v0 v1 v2
  = if coe v0
      then coe du_readRF_880 (coe v1) (coe v2)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.scanT
d_scanT_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_scanT_900 ~v0 v1 = du_scanT_900 v1
du_scanT_900 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_scanT_900 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v5
                         -> coe du_wordList_844 (coe v5)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.scIf
d_scIf_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_scIf_906 ~v0 v1 v2 v3 v4 = du_scIf_906 v1 v2 v3 v4
du_scIf_906 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_scIf_906 v0 v1 v2 v3
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_srscan_840 (coe v1) (coe v2) (coe v3))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.readScan
d_readScan_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_readScan_920 ~v0 v1 v2 = du_readScan_920 v1 v2
du_readScan_920 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_readScan_920 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v6
                         -> case coe v6 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v7
                                -> case coe v7 of
                                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
                                       -> case coe v1 of
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                                              -> case coe v8 of
                                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v9 v10
                                                     -> case coe v10 of
                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v11
                                                            -> case coe v11 of
                                                                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v12
                                                                   -> case coe v12 of
                                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v13 v14
                                                                          -> case coe v14 of
                                                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v15
                                                                                 -> case coe v15 of
                                                                                      2 -> coe
                                                                                             du_scIf_906
                                                                                             (coe
                                                                                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                                                (coe
                                                                                                   du_isConst_862
                                                                                                   (coe
                                                                                                      v4))
                                                                                                (coe
                                                                                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                                                   (coe
                                                                                                      du_pureHT_848
                                                                                                      (coe
                                                                                                         v9))
                                                                                                   (coe
                                                                                                      du_pureHT_848
                                                                                                      (coe
                                                                                                         v13))))
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                v9)
                                                                                             (coe
                                                                                                v13)
                                                                                      _ | coe
                                                                                            geqInt
                                                                                            (coe
                                                                                               v15)
                                                                                            (coe
                                                                                               (2 ::
                                                                                                  Integer)) ->
                                                                                          coe v2
                                                                                      1 -> coe v2
                                                                                      _ -> coe v2
                                                                               _ -> coe v2
                                                                        _ -> coe v2
                                                                 _ -> coe v2
                                                          _ -> coe v2
                                                   _ -> coe v2
                                            _ -> coe v2
                                     _ -> coe v2
                              _ -> coe v2
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.scanOf
d_scanOf_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_scanOf_932 ~v0 v1 v2 v3 = du_scanOf_932 v1 v2 v3
du_scanOf_932 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_scanOf_932 v0 v1 v2
  = if coe v0
      then coe du_readScan_920 (coe v1) (coe v2)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.flatH
d_flatH_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatH_942 ~v0 v1 = du_flatH_942 v1
du_flatH_942 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatH_942 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_flatH_942 (coe v2)) (coe du_flatH_942 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.listHead
d_listHead_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_listHead_952 ~v0 v1 = du_listHead_952 v1
du_listHead_952 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_listHead_952 v0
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
                                -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.headIn
d_headIn_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_headIn_958 ~v0 v1 v2 = du_headIn_958 v1 v2
du_headIn_958 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_headIn_958 v0 v1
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
                      (coe du_headIn_958 (coe v3) (coe v1)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_headIn_958 (coe v4)
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe du_headIn_958 (coe v3) (coe v1))))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_headIn_958 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe du_headIn_958 (coe v3) (coe v1)))))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.rfWC
d_rfWC_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_rfWC_982 ~v0 v1 v2 v3 v4 = du_rfWC_982 v1 v2 v3 v4
du_rfWC_982 ::
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_rfWC_982 v0 v1 v2 v3
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_srfoldW_842 (coe v1) (coe v2) (coe v3))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.rfWIf
d_rfWIf_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
d_rfWIf_996 ~v0 v1 v2 v3 v4 = du_rfWIf_996 v1 v2 v3 v4
du_rfWIf_996 ::
  Bool ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_836
du_rfWIf_996 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Bool.C_true_10
           -> case coe v2 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                  -> case coe v3 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                         -> coe
                              du_rfWC_982
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                 (coe du_isConst_862 (coe v5)) (coe du_pureHT_848 (coe v6)))
                              (coe v1) (coe v5) (coe v6)
                       _ -> coe v4
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.Recognise.Store.rfW
d_rfW_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe T_StoreMap_836
d_rfW_1022 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             du_rfWIf_996
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_flatH_942 (coe v8)) (coe du_isWordT_866 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_headIn_958 (coe v8) (coe (2 :: Integer))))
                (2 :: Integer))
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
                         (coe du_headIn_958 (coe v8) (coe (2 :: Integer))))
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                         (coe (1 :: Integer))))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Store.rightFold?
d_rightFold'63'_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_StoreMap_836
d_rightFold'63'_1052 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_rfOf_890
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_wordList_844 (coe v5)) (coe du_isWordT_866 (coe v3)))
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
                  (coe (0 :: Integer)))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                  (coe (1 :: Integer))))))
-- Once.LinCore.CoreOpt.Recognise.Store.storeFold?
d_storeFold'63'_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_StoreMap_836
d_storeFold'63'_1074 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         du_scanOf_932
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_wordList_844 (coe v5)) (coe du_scanT_900 (coe v3)))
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
                     (coe (0 :: Integer)))
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                        (coe (1 :: Integer)))
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                        (coe (2 :: Integer))))))))
      (coe
         d_rfW_1022 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe du_listHead_952 (coe v5)))
