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
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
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
d_StoreMap_832 a0 = ()
data T_StoreMap_832
  = C_smap_834 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_sfilter_836 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                  Bool MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_sexpand_838 [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] |
    C_srfold_840 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 |
    C_srscan_842 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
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
-- Once.LinCore.CoreOpt.Recognise.Store.wordListT
d_wordListT_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_wordListT_848 ~v0 v1 = du_wordListT_848 v1
du_wordListT_848 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_wordListT_848 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
           -> coe du_wordList_844 (coe v2)
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.headOnly
d_headOnly_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_headOnly_852 ~v0 v1 = du_headOnly_852 v1
du_headOnly_852 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_headOnly_852 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_headOnly_852 (coe v2)) (coe du_headOnly_852 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v2
           -> case coe v2 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_788 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_790 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_878
                   (coe v2))
                (coe du_headOnly_852 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isNilN
d_isNilN_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isNilN_864 ~v0 v1 = du_isNilN_864 v1
du_isNilN_864 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isNilN_864 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_824 v3
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v4
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
                                -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.keptOf
d_keptOf_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_keptOf_866 ~v0 v1 = du_keptOf_866 v1
du_keptOf_866 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_keptOf_866 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_824 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v3
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v6
                                -> case coe v6 of
                                     1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                                     _ | coe geqInt (coe v6) (coe (1 :: Integer)) -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isTailV
d_isTailV_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isTailV_870 ~v0 v1 = du_isTailV_870 v1
du_isTailV_870 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isTailV_870 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v2
           -> case coe v2 of
                1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ | coe geqInt (coe v2) (coe (1 :: Integer)) -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.chainOf
d_chainOf_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_chainOf_872 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_824 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v5 v6
                         -> coe
                              d_chainT_874 (coe v0) (coe v5) (coe du_isTailV_870 (coe v6))
                              (coe v6)
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.chainT
d_chainT_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_chainT_874 v0 v1 v2 v3
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      else coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe d_chainOf_872 (coe v0) (coe v3))
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v4))))
-- Once.LinCore.CoreOpt.Recognise.Store.allHead
d_allHead_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
d_allHead_890 ~v0 v1 = du_allHead_890 v1
du_allHead_890 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Bool
du_allHead_890 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_headOnly_852 (coe v1)) (coe du_allHead_890 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Store.expIf
d_expIf_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_StoreMap_832
d_expIf_896 ~v0 v1 v2 = du_expIf_896 v1 v2
du_expIf_896 ::
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe T_StoreMap_832
du_expIf_896 v0 v1
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_sexpand_838 (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.mapIf
d_mapIf_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_mapIf_902 ~v0 v1 v2 = du_mapIf_902 v1 v2
du_mapIf_902 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_mapIf_902 v0 v1
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_smap_834 (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.filtH
d_filtH_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_filtH_908 ~v0 v1 v2 v3 v4 = du_filtH_908 v1 v2 v3 v4
du_filtH_908 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_filtH_908 v0 v1 v2 v3
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_sfilter_836 (coe v1) (coe v2) (coe v3))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.filtIf
d_filtIf_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_filtIf_922 ~v0 v1 v2 v3 v4 = du_filtIf_922 v1 v2 v3 v4
du_filtIf_922 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_filtIf_922 v0 v1 v2 v3
  = if coe v0
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    du_filtH_908 (coe du_headOnly_852 (coe v4)) (coe v1) (coe v2)
                    (coe v4)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.consOf
d_consOf_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_consOf_940 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
              (coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                 (coe du_keptOf_866 (coe v1))
                 (coe
                    (\ v2 ->
                       coe du_mapIf_902 (coe du_headOnly_852 (coe v2)) (coe v2))))
              (coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                 (coe d_chainOf_872 (coe v0) (coe v1))
                 (coe
                    (\ v2 ->
                       coe du_expIf_896 (coe du_allHead_890 (coe v2)) (coe v2)))) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_826 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                (coe
                   du_filtIf_922
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe du_headOnly_852 (coe v3)) (coe du_isTailV_870 (coe v4)))
                   (coe v3) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe du_keptOf_866 (coe v5)))
                (coe
                   du_filtIf_922
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe du_headOnly_852 (coe v3)) (coe du_isTailV_870 (coe v5)))
                   (coe v3) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                   (coe du_keptOf_866 (coe v4)))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.readStore
d_readStore_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_readStore_954 v0 v1 v2
  = if coe v1
      then case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe d_consOf_940 (coe v0) (coe v3)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.pureHT
d_pureHT_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_pureHT_960 ~v0 v1 = du_pureHT_960 v1
du_pureHT_960 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_pureHT_960 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureHT_960 (coe v2)) (coe du_pureHT_960 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v2
           -> case coe v2 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_788 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_790 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_878
                   (coe v2))
                (coe du_pureHT_960 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.tails
d_tails_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Integer
d_tails_972 ~v0 v1 = du_tails_972 v1
du_tails_972 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Integer
du_tails_972 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v2 v3
           -> coe
                addInt (coe du_tails_972 (coe v2)) (coe du_tails_972 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v2
           -> case coe v2 of
                1 -> coe (1 :: Integer)
                _ | coe geqInt (coe v2) (coe (1 :: Integer)) -> coe v1
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_790 v2 v3
           -> coe du_tails_972 (coe v3)
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isConst
d_isConst_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isConst_982 ~v0 v1 = du_isConst_982 v1
du_isConst_982 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isConst_982 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_788 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isWordT
d_isWordT_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isWordT_986 ~v0 v1 = du_isWordT_986 v1
du_isWordT_986 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isWordT_986 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.rfIf
d_rfIf_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_rfIf_990 ~v0 v1 v2 v3 = du_rfIf_990 v1 v2 v3
du_rfIf_990 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_rfIf_990 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_srfold_840 (coe v1) (coe v2))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.readRF
d_readRF_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_readRF_1000 ~v0 v1 v2 = du_readRF_1000 v1 v2
du_readRF_1000 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_readRF_1000 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                  -> coe
                       du_rfIf_990
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_isConst_982 (coe v3))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe du_pureHT_960 (coe v4))
                             (coe eqInt (coe du_tails_972 (coe v4)) (coe (1 :: Integer)))))
                       (coe v3) (coe v4)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.rfOf
d_rfOf_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_rfOf_1010 ~v0 v1 v2 v3 = du_rfOf_1010 v1 v2 v3
du_rfOf_1010 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_rfOf_1010 v0 v1 v2
  = if coe v0
      then coe du_readRF_1000 (coe v1) (coe v2)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.scanT
d_scanT_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_scanT_1020 ~v0 v1 = du_scanT_1020 v1
du_scanT_1020 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_scanT_1020 v0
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
d_scIf_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_scIf_1026 ~v0 v1 v2 v3 v4 = du_scIf_1026 v1 v2 v3 v4
du_scIf_1026 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_scIf_1026 v0 v1 v2 v3
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_srscan_842 (coe v1) (coe v2) (coe v3))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.readScan
d_readScan_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_readScan_1040 ~v0 v1 v2 = du_readScan_1040 v1 v2
du_readScan_1040 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_readScan_1040 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v4 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_824 v6
                         -> case coe v6 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v7
                                -> case coe v7 of
                                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
                                       -> case coe v1 of
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                                              -> case coe v8 of
                                                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v9 v10
                                                     -> case coe v10 of
                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_824 v11
                                                            -> case coe v11 of
                                                                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v12
                                                                   -> case coe v12 of
                                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v13 v14
                                                                          -> case coe v14 of
                                                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v15
                                                                                 -> case coe v15 of
                                                                                      2 -> coe
                                                                                             du_scIf_1026
                                                                                             (coe
                                                                                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                                                (coe
                                                                                                   du_isConst_982
                                                                                                   (coe
                                                                                                      v4))
                                                                                                (coe
                                                                                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                                                   (coe
                                                                                                      du_pureHT_960
                                                                                                      (coe
                                                                                                         v9))
                                                                                                   (coe
                                                                                                      du_pureHT_960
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
d_scanOf_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
d_scanOf_1052 ~v0 v1 v2 v3 = du_scanOf_1052 v1 v2 v3
du_scanOf_1052 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_StoreMap_832
du_scanOf_1052 v0 v1 v2
  = if coe v0
      then coe du_readScan_1040 (coe v1) (coe v2)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.storeFold?
d_storeFold'63'_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_StoreMap_832
d_storeFold'63'_1072 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         d_readStore_954 (coe v0)
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_wordList_844 (coe v5))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe du_wordListT_848 (coe v3))
               (coe
                  du_isNilN_864
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1608 (coe v0)
                     (coe v1) (coe v2)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
                        (coe v3))
                     (coe v3) (coe v4) (coe v6)
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_866 (coe v2))
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))))))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1608 (coe v0)
            (coe v1) (coe v2)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
               (coe v3))
            (coe v3) (coe v4) (coe v6)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_866 (coe v2))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                     (coe (0 :: Integer)))
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                     (coe (1 :: Integer)))))))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
         (coe
            du_rfOf_1010
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe du_wordList_844 (coe v5)) (coe du_isWordT_986 (coe v3)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1608 (coe v0)
               (coe v1) (coe v2)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
                  (coe v3))
               (coe v3) (coe v4) (coe v6)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_866 (coe v2))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1608 (coe v0)
               (coe v1) (coe v2)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
                  (coe v3))
               (coe v3) (coe v4) (coe v6)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_866 (coe v2))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                        (coe (0 :: Integer)))
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                        (coe (1 :: Integer)))))))
         (coe
            du_scanOf_1052
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe du_wordList_844 (coe v5)) (coe du_scanT_1020 (coe v3)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1608 (coe v0)
               (coe v1) (coe v2)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
                  (coe v3))
               (coe v3) (coe v4) (coe v6)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_866 (coe v2))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                  (coe
                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1608 (coe v0)
               (coe v1) (coe v2)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v5)
                  (coe v3))
               (coe v3) (coe v4) (coe v6)
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_866 (coe v2))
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
                           (coe (2 :: Integer)))))))))
