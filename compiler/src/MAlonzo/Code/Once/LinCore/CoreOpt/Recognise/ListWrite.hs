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
-- Once.LinCore.CoreOpt.Recognise.ListWrite.ListWrite
d_ListWrite_840 a0 = ()
data T_ListWrite_840
  = C_lwrite_850 (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                 [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]]
-- Once.LinCore.CoreOpt.Recognise.ListWrite.ListWrite.keep
d_keep_846 ::
  T_ListWrite_840 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_keep_846 v0
  = case coe v0 of
      C_lwrite_850 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.ListWrite.ListWrite.cells
d_cells_848 ::
  T_ListWrite_840 ->
  [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]]
d_cells_848 v0
  = case coe v0 of
      C_lwrite_850 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.ListWrite.headL
d_headL_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_headL_852 ~v0 v1 = du_headL_852 v1
du_headL_852 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_headL_852 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_headL_852 (coe v2)) (coe du_headL_852 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.headOf
d_headOf_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_headOf_862 ~v0 v1 = du_headOf_862 v1
du_headOf_862 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_headOf_862 v0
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
                                     (coe du_headL_852 (coe v4))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.headT
d_headT_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_headT_868 ~v0 v1 = du_headT_868 v1
du_headT_868 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_headT_868 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v2
           -> coe du_headOf_862 (coe v2)
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read.cellsOf
d_cellsOf_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]]
d_cellsOf_880 ~v0 v1 v2 v3 = du_cellsOf_880 v1 v2 v3
du_cellsOf_880 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [[MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]]
du_cellsOf_880 v0 v1 v2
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
                                            (coe du_cellsOf_880 (coe v0) (coe v1) (coe v7))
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
d_kept_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_840
d_kept_892 ~v0 v1 v2 v3 v4 = du_kept_892 v1 v2 v3 v4
du_kept_892 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_840
du_kept_892 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe du_cellsOf_880 (coe v0) (coe v1) (coe v3))
      (coe
         (\ v4 ->
            coe
              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
              (coe C_lwrite_850 (coe v2) (coe v4))))
-- Once.LinCore.CoreOpt.Recognise.ListWrite.Read.consOf
d_consOf_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_840
d_consOf_900 ~v0 v1 v2 v3 = du_consOf_900 v1 v2 v3
du_consOf_900 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe T_ListWrite_840
du_consOf_900 v0 v1 v2
  = let v3
          = coe
              du_kept_892 (coe v0) (coe v1)
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v2) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v4 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_own_928
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v0)
                   (coe v4))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_1000
                      (coe v0) (coe v6))
                   (coe
                      du_kept_892 (coe v0) (coe v1)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
                      (coe v5))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_isVar_1000
                         (coe v0) (coe v5))
                      (coe
                         du_kept_892 (coe v0) (coe v1)
                         (coe
                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
                         (coe v6))
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Recognise.ListWrite.listWrite?
d_listWrite'63'_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_ListWrite_840
d_listWrite'63'_918 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe du_headOf_862 (coe v6))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe du_headT_868 (coe v4))
              (coe
                 du_read_934 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                 (coe v7)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_862
                    (coe v0)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 (coe v8)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))
                    (coe (0 :: Integer))))))
-- Once.LinCore.CoreOpt.Recognise.ListWrite._.read
d_read_934 ::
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
  Maybe T_ListWrite_840
d_read_934 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9
  = du_read_934 v0 v1 v2 v3 v4 v5 v7 v8 v9
du_read_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe T_ListWrite_840
du_read_934 v0 v1 v2 v3 v4 v5 v6 v7 v8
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
                                du_consOf_900
                                (coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v10 (1 :: Integer))
                                (coe v8) (coe v12))
                             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)))))
      _ -> MAlonzo.RTE.mazUnreachableError
