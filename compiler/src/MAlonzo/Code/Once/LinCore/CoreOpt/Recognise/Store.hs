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
d_SV_762 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Store.StoreMap
d_StoreMap_816 a0 = ()
data T_StoreMap_816
  = C_smap_818 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 |
    C_sfilter_820 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
                  Bool MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 |
    C_sexpand_822 [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758] |
    C_srfold_824 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
-- Once.LinCore.CoreOpt.Recognise.Store.wordList
d_wordList_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_wordList_826 ~v0 v1 = du_wordList_826 v1
du_wordList_826 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_wordList_826 v0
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
d_wordListT_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_wordListT_830 ~v0 v1 = du_wordListT_830 v1
du_wordListT_830 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_wordListT_830 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
           -> coe du_wordList_826 (coe v2)
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.headOnly
d_headOnly_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_headOnly_834 ~v0 v1 = du_headOnly_834 v1
du_headOnly_834 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_headOnly_834 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_headOnly_834 (coe v2)) (coe du_headOnly_834 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768 v2
           -> case coe v2 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_772 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_774 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_862
                   (coe v2))
                (coe du_headOnly_834 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isNilN
d_isNilN_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_isNilN_846 ~v0 v1 = du_isNilN_846 v1
du_isNilN_846 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_isNilN_846 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_808 v3
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_764 v4
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760
                                -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.keptOf
d_keptOf_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
d_keptOf_848 ~v0 v1 = du_keptOf_848 v1
du_keptOf_848 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758
du_keptOf_848 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_808 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_766 v3
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762 v4 v5
                         -> case coe v5 of
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768 v6
                                -> case coe v6 of
                                     1 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                                     _ | coe geqInt (coe v6) (coe (1 :: Integer)) -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isTailV
d_isTailV_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_isTailV_852 ~v0 v1 = du_isTailV_852 v1
du_isTailV_852 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_isTailV_852 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768 v2
           -> case coe v2 of
                1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ | coe geqInt (coe v2) (coe (1 :: Integer)) -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.chainOf
d_chainOf_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758]
d_chainOf_854 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_808 v3
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_766 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762 v5 v6
                         -> coe
                              d_chainT_856 (coe v0) (coe v5) (coe du_isTailV_852 (coe v6))
                              (coe v6)
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.chainT
d_chainT_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758]
d_chainT_856 v0 v1 v2 v3
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      else coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe d_chainOf_854 (coe v0) (coe v3))
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v4))))
-- Once.LinCore.CoreOpt.Recognise.Store.allHead
d_allHead_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758] -> Bool
d_allHead_872 ~v0 v1 = du_allHead_872 v1
du_allHead_872 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758] -> Bool
du_allHead_872 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_headOnly_834 (coe v1)) (coe du_allHead_872 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Store.expIf
d_expIf_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758] ->
  Maybe T_StoreMap_816
d_expIf_878 ~v0 v1 v2 = du_expIf_878 v1 v2
du_expIf_878 ::
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758] ->
  Maybe T_StoreMap_816
du_expIf_878 v0 v1
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_sexpand_822 (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.mapIf
d_mapIf_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_mapIf_884 ~v0 v1 v2 = du_mapIf_884 v1 v2
du_mapIf_884 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
du_mapIf_884 v0 v1
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_smap_818 (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.filtH
d_filtH_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_filtH_890 ~v0 v1 v2 v3 v4 = du_filtH_890 v1 v2 v3 v4
du_filtH_890 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
du_filtH_890 v0 v1 v2 v3
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_sfilter_820 (coe v1) (coe v2) (coe v3))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.filtIf
d_filtIf_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_filtIf_904 ~v0 v1 v2 v3 v4 = du_filtIf_904 v1 v2 v3 v4
du_filtIf_904 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
du_filtIf_904 v0 v1 v2 v3
  = if coe v0
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    du_filtH_890 (coe du_headOnly_834 (coe v4)) (coe v1) (coe v2)
                    (coe v4)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.consOf
d_consOf_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_consOf_922 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
              (coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                 (coe du_keptOf_848 (coe v1))
                 (coe
                    (\ v2 ->
                       coe du_mapIf_884 (coe du_headOnly_834 (coe v2)) (coe v2))))
              (coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                 (coe d_chainOf_854 (coe v0) (coe v1))
                 (coe
                    (\ v2 ->
                       coe du_expIf_878 (coe du_allHead_872 (coe v2)) (coe v2)))) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_810 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                (coe
                   du_filtIf_904
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe du_headOnly_834 (coe v3)) (coe du_isTailV_852 (coe v4)))
                   (coe v3) (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe du_keptOf_848 (coe v5)))
                (coe
                   du_filtIf_904
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe du_headOnly_834 (coe v3)) (coe du_isTailV_852 (coe v5)))
                   (coe v3) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                   (coe du_keptOf_848 (coe v4)))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.readStore
d_readStore_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_readStore_936 v0 v1 v2
  = if coe v1
      then case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe d_consOf_922 (coe v0) (coe v3)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.pureHT
d_pureHT_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_pureHT_942 ~v0 v1 = du_pureHT_942 v1
du_pureHT_942 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_pureHT_942 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureHT_942 (coe v2)) (coe du_pureHT_942 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768 v2
           -> case coe v2 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_772 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_774 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_862
                   (coe v2))
                (coe du_pureHT_942 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.tails
d_tails_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Integer
d_tails_954 ~v0 v1 = du_tails_954 v1
du_tails_954 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Integer
du_tails_954 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_762 v2 v3
           -> coe
                addInt (coe du_tails_954 (coe v2)) (coe du_tails_954 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_768 v2
           -> case coe v2 of
                1 -> coe (1 :: Integer)
                _ | coe geqInt (coe v2) (coe (1 :: Integer)) -> coe v1
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_774 v2 v3
           -> coe du_tails_954 (coe v3)
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isConst
d_isConst_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
d_isConst_964 ~v0 v1 = du_isConst_964 v1
du_isConst_964 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 -> Bool
du_isConst_964 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_772 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.isWordT
d_isWordT_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isWordT_968 ~v0 v1 = du_isWordT_968 v1
du_isWordT_968 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isWordT_968 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Store.rfIf
d_rfIf_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_rfIf_972 ~v0 v1 v2 v3 = du_rfIf_972 v1 v2 v3
du_rfIf_972 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
du_rfIf_972 v0 v1 v2
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_srfold_824 (coe v1) (coe v2))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.readRF
d_readRF_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_readRF_982 ~v0 v1 v2 = du_readRF_982 v1 v2
du_readRF_982 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
du_readRF_982 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                  -> coe
                       du_rfIf_972
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_isConst_964 (coe v3))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe du_pureHT_942 (coe v4))
                             (coe eqInt (coe du_tails_954 (coe v4)) (coe (1 :: Integer)))))
                       (coe v3) (coe v4)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Store.rfOf
d_rfOf_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
d_rfOf_992 ~v0 v1 v2 v3 = du_rfOf_992 v1 v2 v3
du_rfOf_992 ::
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_758 ->
  Maybe T_StoreMap_816
du_rfOf_992 v0 v1 v2
  = if coe v0
      then coe du_readRF_982 (coe v1) (coe v2)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Recognise.Store.storeFold?
d_storeFold'63'_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_StoreMap_816
d_storeFold'63'_1012 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         d_readStore_936 (coe v0)
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_wordList_826 (coe v5))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe du_wordListT_830 (coe v3))
               (coe
                  du_isNilN_846
                  (coe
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
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760))))))
         (coe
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
                     (coe (1 :: Integer)))))))
      (coe
         du_rfOf_992
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_wordList_826 (coe v5)) (coe du_isWordT_968 (coe v3)))
         (coe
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
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_760)))
         (coe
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
                     (coe (1 :: Integer)))))))
