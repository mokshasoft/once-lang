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
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Integer.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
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
-- Once.LinCore.CoreOpt.Recognise.Verdict._.LTy
d_LTy_78 a0 = ()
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
-- Once.LinCore.CoreOpt.Recognise.Verdict._.lentOn
d_lentOn_304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool
d_lentOn_304 ~v0 = du_lentOn_304
du_lentOn_304 :: Bool
du_lentOn_304
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.CoreOpt.Recognise.Verdict._.shapeF
d_shapeF_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_414 ~v0 = du_shapeF_414
du_shapeF_414 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_414
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.CoreOpt.Recognise.Verdict._.StoreMap
d_StoreMap_778 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.MonoidFold
d_MonoidFold_812 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict._.Reason
d_Reason_814 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Verdict.Verdict
d_Verdict_874 a0 = ()
data T_Verdict_874
  = C_forward'45'monoid_876 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 |
    C_general_878 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_Reason_1188 |
    C_store'45'map_880 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836
-- Once.LinCore.CoreOpt.Recognise.Verdict.storeOr
d_storeOr_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  T_Verdict_874 -> T_Verdict_874
d_storeOr_882 ~v0 v1 v2 = du_storeOr_882 v1 v2
du_storeOr_882 ::
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  T_Verdict_874 -> T_Verdict_874
du_storeOr_882 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             C_general_878 v3 -> coe C_store'45'map_880 (coe v2)
             _ -> coe v1
      _ -> coe v1
-- Once.LinCore.CoreOpt.Recognise.Verdict.monoidVerdict
d_monoidVerdict_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_Reason_1188 ->
  T_Verdict_874
d_monoidVerdict_892 ~v0 v1 v2 = du_monoidVerdict_892 v1 v2
du_monoidVerdict_892 ::
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_Reason_1188 ->
  T_Verdict_874
du_monoidVerdict_892 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe C_forward'45'monoid_876 (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_general_878 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.LentV
d_LentV_900 a0 a1 = ()
data T_LentV_900
  = C_is'45'blist_902 | C_is'45'list_906 | C_is'45'nat_908
-- Once.LinCore.CoreOpt.Recognise.Verdict.lent?
d_lent'63'_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Maybe T_LentV_900
d_lent'63'_912 ~v0 v1 = du_lent'63'_912 v1
du_lent'63'_912 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Maybe T_LentV_900
du_lent'63'_912 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_is'45'nat_908)
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v4 v5
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v6
                                -> case coe v5 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                       -> coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe C_is'45'list_906)
                                     _ -> coe v1
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v6 v7
                                -> case coe v6 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                       -> case coe v7 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                              -> case coe v5 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe C_is'45'blist_902)
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.Verdict.lentVia
d_lentVia_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe T_LentV_900 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_lentVia_926 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v8 of
             C_is'45'blist_902
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
                    (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140))
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))
                    (coe v7)
             C_is'45'list_906
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v10 v11
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v12 v13
                             -> coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
                                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                        (coe v12)
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))
                                  (coe v7)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_is'45'nat_908
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_natFold'63'_1160
                    (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.lentRead
d_lentRead_956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_lentRead_956 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_lentVia_926 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe du_lent'63'_912 (coe v5)) (coe v6)
-- Once.LinCore.CoreOpt.Recognise.Verdict.lentBack
d_lentBack_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe T_LentV_900 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836
d_lentBack_974 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v8 of
             C_is'45'blist_902
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_is'45'list_906
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v10 v11
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v12 v13
                             -> coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.d_rightFold'63'_1170
                                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                        (coe v12)
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))
                                  (coe v7)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_is'45'nat_908 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.foldVerdict
d_foldVerdict_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Verdict_874
d_foldVerdict_1008 v0 v1 v2 ~v3 ~v4 v5 v6 v7 v8 v9
  = du_foldVerdict_1008 v0 v1 v2 v5 v6 v7 v8 v9
du_foldVerdict_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Verdict_874
du_foldVerdict_1008 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
        -> coe
             du_storeOr_882
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.d_storeFold'63'_1192
                (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v2)
                   (coe v6))
                (coe v3) (coe v4) (coe v5) (coe v7))
             (coe
                du_monoidVerdict_892
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
                   (coe v0) (coe v1)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v2)
                      (coe v6))
                   (coe v3) (coe v4) (coe v5) (coe v7))
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidWhy_1398
                   (coe v0) (coe v1)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v2)
                      (coe v6))
                   (coe v3) (coe v4) (coe v5) (coe v7)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
        -> coe
             du_storeOr_882
             (coe
                d_lentBack_974 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v2)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                (coe v3) (coe v4) (coe v5) (coe du_lent'63'_912 (coe v5)) (coe v7))
             (coe
                du_monoidVerdict_892
                (coe
                   d_lentRead_956 (coe v0) (coe v1)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v2)
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                   (coe v3) (coe v4) (coe v5) (coe v7))
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_lent'45'no'45'arm_1208))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.verdict-lent
d_verdict'45'lent_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_verdict'45'lent_1040 = erased
-- Once.LinCore.CoreOpt.Recognise.Verdict._.go
d_go_1062 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.T_StoreMap_836 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1062 = erased
-- Once.LinCore.CoreOpt.Recognise.Verdict.typeS
d_typeS_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_typeS_1072 ~v0 v1 = du_typeS_1072 v1
du_typeS_1072 ::
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_typeS_1072 v0
  = case coe v0 of
      MAlonzo.Code.Once.Arith.Type.C_NInt_8
        -> coe ("Int" :: Data.Text.Text)
      MAlonzo.Code.Once.Arith.Type.C_NFloat_10
        -> coe ("Float" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.operS
d_operS_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_operS_1074 ~v0 v1 v2 = du_operS_1074 v1 v2
du_operS_1074 ::
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_operS_1074 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Arith.Type.C_NInt_8
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("Int " :: Data.Text.Text) v1
      MAlonzo.Code.Once.Arith.Type.C_NFloat_10
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("Float " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1
                ("." :: Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.rootS
d_rootS_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_rootS_1084 ~v0 ~v1 v2 v3 = du_rootS_1084 v2 v3
du_rootS_1084 ::
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_rootS_1084 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.Arith.Machine.IR.C_alit_14 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_typeS_1072 (coe MAlonzo.Code.Once.Arith.Type.C_NInt_8))
             (" literal" :: Data.Text.Text)
      MAlonzo.Code.Once.Arith.Machine.IR.C_aflit_16 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_typeS_1072 (coe MAlonzo.Code.Once.Arith.Type.C_NFloat_10))
             (" literal" :: Data.Text.Text)
      MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_typeS_1072 (coe v0)) (" input" :: Data.Text.Text)
      MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v3 v4
        -> coe du_operS_1074 (coe v0) (coe ("+" :: Data.Text.Text))
      MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v3 v4
        -> coe du_operS_1074 (coe v0) (coe ("-" :: Data.Text.Text))
      MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32 v3 v4
        -> coe du_operS_1074 (coe v0) (coe ("*" :: Data.Text.Text))
      MAlonzo.Code.Once.Arith.Machine.IR.C_adiv_36 v3 v4
        -> coe du_operS_1074 (coe v0) (coe ("/" :: Data.Text.Text))
      MAlonzo.Code.Once.Arith.Machine.IR.C_amod_38 v2 v3
        -> coe
             du_operS_1074 (coe MAlonzo.Code.Once.Arith.Type.C_NInt_8)
             (coe ("%" :: Data.Text.Text))
      MAlonzo.Code.Once.Arith.Machine.IR.C_aneg_42 v3
        -> coe du_operS_1074 (coe v0) (coe ("-" :: Data.Text.Text))
      MAlonzo.Code.Once.Arith.Machine.IR.C_ai2f_44 v2
        -> coe ("Int to Float" :: Data.Text.Text)
      MAlonzo.Code.Once.Arith.Machine.IR.C_acmp_46 v2 v3 v4
        -> coe ("Int comparison" :: Data.Text.Text)
      MAlonzo.Code.Once.Arith.Machine.IR.C_afcmp_48 v2 v3 v4
        -> coe ("Float comparison" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.opS
d_opS_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_opS_1108 ~v0 ~v1 ~v2 v3 v4 = du_opS_1108 v3 v4
du_opS_1108 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_opS_1108 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Data.String.Base.d_intersperse_30
              ("." :: Data.Text.Text)
              (MAlonzo.Code.Once.Spec.Name.d_parts_10 (coe v0)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v3 v4 v5
           -> coe du_rootS_1084 (coe v4) (coe v5)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Recognise.Verdict.showReason
d_showReason_1116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_Reason_1188 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showReason_1116 ~v0 v1 = du_showReason_1116 v1
du_showReason_1116 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_Reason_1188 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showReason_1116 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_not'45'word'45'list_1190
        -> coe ("not a list of words" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_result'45'not'45'head_1192
        -> coe ("result not the head's type" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_alg'45'unreadable_1194
        -> coe ("algebra not readable" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_nil'45'not'45'constant_1196
        -> coe ("nil not a constant" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_tail'45'unused_1198
        -> coe ("tail unused" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_tail'45'twice_1200
        -> coe ("tail used twice" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_not'45'op_1202
        -> coe ("not an op of the head and the tail" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_op'45'not'45'monoid_1204 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("op not a monoid: " :: Data.Text.Text)
             (coe
                du_opS_1108
                (coe
                   MAlonzo.Code.Once.SigOp.Info.d_name_116
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
                (coe
                   MAlonzo.Code.Once.SigOp.Info.d_sem_118
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_case'45'not'45'arm_1206
        -> coe ("case arm not the tail or its own head" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_lent'45'no'45'arm_1208
        -> coe ("lent fold: no lent arm" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict.showVerdict
d_showVerdict_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Verdict_874 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showVerdict_1120 ~v0 v1 = du_showVerdict_1120 v1
du_showVerdict_1120 ::
  T_Verdict_874 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showVerdict_1120 v0
  = case coe v0 of
      C_forward'45'monoid_876 v1
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852 v2 v3 v4 v5
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("forward-monoid(+" :: Data.Text.Text)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (coe du_genPart_1134 (coe v3))
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (coe du_nilPart_1138 (coe v2)) (")" :: Data.Text.Text)))
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mcase_858 v2 v3
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("forward-monoid(" :: Data.Text.Text)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (coe du_opName_1152 (coe v3))
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (coe du_nilT_1154 (coe v3) (coe v2))
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (", zero=" :: Data.Text.Text)
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (coe du_tagName_1150 (coe v3)) (")" :: Data.Text.Text)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_general_878 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("general(" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showReason_1116 (coe v1)) (")" :: Data.Text.Text))
      C_store'45'map_880 v1
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_smap_838 v2
               -> coe ("store-map(in place)" :: Data.Text.Text)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_sfilter_840 v2 v3 v4
               -> coe ("store-filter(in place)" :: Data.Text.Text)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_sexpand_842 v2
               -> coe ("store-expand(in place)" :: Data.Text.Text)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_srfold_844 v2 v3
               -> coe ("right-fold(reversed in place)" :: Data.Text.Text)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_srscan_846 v2 v3 v4
               -> coe ("scan(reversed in place)" :: Data.Text.Text)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store.C_srfoldW_848 v2 v3 v4
               -> coe ("right-fold(reversed in place)" :: Data.Text.Text)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict._.genPart
d_genPart_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_genPart_1134 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_genPart_1134 v5
du_genPart_1134 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_genPart_1134 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18
        -> coe ("" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (", g=const " :: Data.Text.Text)
             (MAlonzo.Code.Data.Integer.Show.d_show_6 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Verdict._.nilPart
d_nilPart_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool -> Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nilPart_1138 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_nilPart_1138 v5
du_nilPart_1138 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nilPart_1138 v0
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
-- Once.LinCore.CoreOpt.Recognise.Verdict._.tagName
d_tagName_1150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Bool -> Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagName_1150 ~v0 ~v1 ~v2 v3 = du_tagName_1150 v3
du_tagName_1150 ::
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagName_1150 v0
  = if coe v0
      then coe ("true" :: Data.Text.Text)
      else coe ("false" :: Data.Text.Text)
-- Once.LinCore.CoreOpt.Recognise.Verdict._.opName
d_opName_1152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Bool -> Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_opName_1152 ~v0 ~v1 ~v2 v3 = du_opName_1152 v3
du_opName_1152 ::
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_opName_1152 v0
  = if coe v0
      then coe ("or" :: Data.Text.Text)
      else coe ("and" :: Data.Text.Text)
-- Once.LinCore.CoreOpt.Recognise.Verdict._.nilT
d_nilT_1154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool -> Bool -> Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nilT_1154 ~v0 ~v1 ~v2 v3 v4 = du_nilT_1154 v3 v4
du_nilT_1154 ::
  Bool -> Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nilT_1154 v0 v1
  = if coe v0
      then if coe v1
             then coe (", nil=true" :: Data.Text.Text)
             else coe ("" :: Data.Text.Text)
      else (if coe v1
              then coe ("" :: Data.Text.Text)
              else coe (", nil=false" :: Data.Text.Text))
