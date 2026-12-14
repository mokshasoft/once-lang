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

module MAlonzo.Code.Once.LinCore.CoreOpt.KnownSelect where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.LinCore.Core.BoolSwap
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.KnownSelect._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.KnownSelect._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.KnownSelect._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.KnownSelect.pureK
d_pureK_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_pureK_792 ~v0 ~v1 v2 v3 v4 v5 = du_pureK_792 v2 v3 v4 v5
du_pureK_792 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_pureK_792 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureK_792 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_pureK_792 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe du_pureK_792 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_pureK_792 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v9 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v14 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                       -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v10 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                       -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_pureK_792 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe v1) (coe v2) (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_pureK_792 (coe v10) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_pureK_792 (coe v11) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v7
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v8
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownSelect.injOf
d_injOf_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe Bool
d_injOf_820 ~v0 ~v1 v2 v3 v4 v5 = du_injOf_820 v2 v3 v4 v5
du_injOf_820 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe Bool
du_injOf_820 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_pureK_792 (coe v0) (coe v1) (coe v6) (coe v10))
                (coe du_injOf_820 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_injOf_820 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe v1) (coe v2) (coe v8)
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownSelect.SelV
d_SelV_838 a0 a1 a2 a3 a4 a5 = ()
data T_SelV_838 = C_sv_850 | C_nsv_856
-- Once.LinCore.CoreOpt.KnownSelect.selV
d_selV_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_SelV_838
d_selV_868 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_selV_868 v4 v5
du_selV_868 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_SelV_838
du_selV_868 v0 v1
  = let v2 = coe C_nsv_856 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> case coe v7 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
                  -> case coe v0 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                -> case coe v14 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                                       -> case coe v4 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                              -> case coe v20 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v21 v22
                                                     -> case coe v21 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
                                                            -> case coe v22 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
                                                                   -> coe C_sv_850
                                                                 _ -> coe v2
                                                          _ -> coe v2
                                                   _ -> coe v2
                                            _ -> coe v2
                                     _ -> coe v2
                              _ -> coe v2
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.KnownSelect.selS
d_selS_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe Bool ->
  Maybe Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_selS_882 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_selS_882 v4 v5 v6 v7
du_selS_882 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe Bool ->
  Maybe Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_selS_882 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
           -> if coe v5
                then case coe v2 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                         -> if coe v6
                              then coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                              (coe v0)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                                           v3))
                              else coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                 (coe v0)
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                              v3)))
                       _ -> coe v4
                else (case coe v2 of
                        MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                          -> if coe v6
                               then coe
                                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                                            v3))
                               else coe
                                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                                            v3))
                        _ -> coe v4)
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownSelect.selR
d_selR_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_selR_908 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_selR_908 v2 v4 v6 v7 v8 v9 v10
du_selR_908 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_selR_908 v0 v1 v2 v3 v4 v5 v6
  = let v7 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Agda.Builtin.Bool.C_true_10
           -> case coe v6 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                  -> coe
                       du_selS_882 (coe v1)
                       (coe
                          du_injOf_820 (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                          (coe v3))
                       (coe
                          du_injOf_820 (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                          (coe v4))
                       (coe v5)
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.CoreOpt.KnownSelect.pickT
d_pickT_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickT_934 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_pickT_934 v5 v6
du_pickT_934 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickT_934 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownSelect.selC
d_selC_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SelV_838 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_selC_960 ~v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_selC_960 v2 v4 v5 v6 v7 v8 v9 v10
du_selC_960 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SelV_838 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_selC_960 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_sv_850
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v11 v14 v15
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> coe
                           du_pickT_934
                           (coe
                              du_selR_908 (coe v0) (coe v16)
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_flatL_836
                                 (coe v16))
                              (coe v4) (coe v5) (coe v15)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.BoolSwap.du_isBool_840 (coe v3)))
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v16)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v16)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v16)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974) v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_nsv_856
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v1)
                (coe v2))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
