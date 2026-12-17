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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.ListWrite where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Recognise.ListWrite._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.ListWrite._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.ListWrite._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.ListWrite._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.ListWrite._.SV
d_SV_778 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Work
d_Work_842 a0 = ()
data T_Work_842
  = C_write_844 [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]] |
    C_branch_846 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                 T_Work_842 T_Work_842
-- Once.LinCore.CoreOpt.Recognise.ListWrite.ListWrite
d_ListWrite_848 a0 = ()
data T_ListWrite_848
  = C_lwrite_854 (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                 [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]] |
    C_lwork_856 T_Work_842
-- Once.LinCore.CoreOpt.Recognise.ListWrite.splitV
d_splitV_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_splitV_858 ~v0 v1 = du_splitV_858 v1
du_splitV_858 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_splitV_858 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v2 v3
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du_map_64
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4)))
                              (coe v3))
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4)))
                              (coe v3))))
                   (coe du_splitV_858 (coe v2)))
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du_map_64
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                              (coe v2)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                              (coe v2)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))))
                   (coe du_splitV_858 (coe v3)))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v2
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du_map_64
                (\ v3 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))))
                (coe du_splitV_858 (coe v2))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v2 v3
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du_map_64
                (\ v4 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 (coe v2)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 (coe v2)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))))
                (coe du_splitV_858 (coe v3))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v2
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du_map_64
                (\ v3 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))))
                (coe du_splitV_858 (coe v2))
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v2 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4)))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.headL
d_headL_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_headL_890 ~v0 v1 = du_headL_890 v1
du_headL_890 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_headL_890 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_headL_890 (coe v2)) (coe du_headL_890 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.headOf
d_headOf_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_headOf_900 ~v0 v1 = du_headOf_900 v1
du_headOf_900 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_headOf_900 v0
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
                                     (coe du_headL_890 (coe v4))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.headT
d_headT_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_headT_906 ~v0 v1 = du_headT_906 v1
du_headT_906 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_headT_906 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
           -> coe du_headOf_900 (coe v2)
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read.cellsOf
d_cellsOf_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]]
d_cellsOf_918 ~v0 v1 v2 v3 = du_cellsOf_918 v1 v2 v3
du_cellsOf_918 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]]
du_cellsOf_918 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v4
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v6 v7
                         -> coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_fieldsOf_1194
                                 (coe v1) (coe v6))
                              (coe
                                 (\ v8 ->
                                    coe
                                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                      (coe
                                         MAlonzo.Code.Data.Bool.ListAction.du_all_18
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_own_928
                                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                            (coe v0))
                                         (coe v8))
                                      (coe
                                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_1000
                                            (coe v0) (coe v7))
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v8)
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                         (coe
                                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                            (coe du_cellsOf_918 (coe v0) (coe v1) (coe v7))
                                            (coe
                                               (\ v9 ->
                                                  coe
                                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                    (coe
                                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                       (coe v8) (coe v9))))))
                                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read.kept
d_kept_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_848
d_kept_930 ~v0 v1 v2 v3 v4 = du_kept_930 v1 v2 v3 v4
du_kept_930 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_848
du_kept_930 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe du_cellsOf_918 (coe v0) (coe v1) (coe v3))
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
              (coe C_lwrite_854 (coe v2) (coe v4))))
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read.workOf
d_workOf_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_Work_842
d_workOf_938 v0 v1 v2 v3 v4
  = case coe v3 of
      0 -> coe
             MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe C_write_844)
             (coe du_cellsOf_918 (coe v1) (coe v2) (coe v4))
      _ -> let v5 = subInt (coe v3) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe C_write_844)
                   (coe du_cellsOf_918 (coe v1) (coe v2) (coe v4)))
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                   (coe du_splitV_858 (coe v4))
                   (coe du_sides_950 (coe v0) (coe v1) (coe v2) (coe v5))))
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read._.sides
d_sides_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Work_842
d_sides_950 v0 v1 v2 v3 ~v4 v5 = du_sides_950 v0 v1 v2 v3 v5
du_sides_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Work_842
du_sides_950 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_own_928
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v1)
                       (coe v5))
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                       (coe d_workOf_938 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7))
                       (coe
                          (\ v9 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_map_64
                               (coe C_branch_846 (coe v5) (coe v9))
                               (d_workOf_938 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)))))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read.plainOr
d_plainOr_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_848
d_plainOr_960 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'60''8739''62'__80
      (coe
         du_kept_930 (coe v1) (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v3))
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe C_lwork_856)
         (d_workOf_938
            (coe v0) (coe v1) (coe v2) (coe (3 :: Integer)) (coe v3)))
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read.consOf
d_consOf_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_848
d_consOf_964 v0 v1 v2 v3
  = let v4 = d_plainOr_960 (coe v0) (coe v1) (coe v2) (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v5 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_own_928
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v1)
                   (coe v5))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_1000
                      (coe v1) (coe v7))
                   (coe
                      du_kept_930 (coe v1) (coe v2)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_1000
                         (coe v1) (coe v6))
                      (coe
                         du_kept_930 (coe v1) (coe v2)
                         (coe
                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
                         (coe v7))
                      (coe d_plainOr_960 (coe v0) (coe v1) (coe v2) (coe v3))))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v4)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.listWrite?
d_listWrite'63'_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_ListWrite_848
d_listWrite'63'_984 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe du_headOf_900 (coe v6))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe du_headT_906 (coe v4))
              (coe
                 du_read_1000 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v7)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 (coe v8)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))
                    (coe (0 :: Integer))))))
-- Once.LinCore.CoreOpt.Recognise.ListWrite._.read
d_read_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe T_ListWrite_848
d_read_1000 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9
  = du_read_1000 v0 v1 v2 v3 v4 v5 v7 v8 v9
du_read_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe T_ListWrite_848
du_read_1000 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776)))
             (coe
                (\ v11 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
                        (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                           (coe v9)))
                     (coe
                        (\ v12 ->
                           coe
                             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isNil_1220
                                (coe v11))
                             (coe
                                d_consOf_964 (coe v0)
                                (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v10 (1 :: Integer))
                                (coe v8) (coe v12))
                             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))))
      _ -> MAlonzo.RTE.mazUnreachableError
