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
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core.BoolSwap
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Structural
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.KnownSelect._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.KnownSelect._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.KnownSelect._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.KnownSelect._.Pure
d_Pure_782 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt.KnownSelect.Inj
d_Inj_826 a0 a1 a2 a3 a4 a5 a6 = ()
data T_Inj_826
  = C_in'45'l_836 | C_in'45'r_844 |
    C_in'45''8728'_860 T_Inj_826
                       MAlonzo.Code.Once.LinCore.CoreOpt.Structural.T_Pure_922 |
    C_in'45'b_872 T_Inj_826
-- Once.LinCore.CoreOpt.KnownSelect.InjT
d_InjT_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_InjT_882 = erased
-- Once.LinCore.CoreOpt.KnownSelect.injOf
d_injOf_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_injOf_898 ~v0 ~v1 v2 v3 v4 v5 = du_injOf_898 v2 v3 v4 v5
du_injOf_898 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_injOf_898 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
                (coe
                   (\ v11 v12 ->
                      coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v11))
                        (coe
                           C_in'45''8728'_860
                           (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v11)) v12)))
                (coe du_injOf_898 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Structural.du_pure'63'_1040
                   (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe C_in'45'l_836))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe C_in'45'r_844))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                (coe
                   (\ v9 ->
                      coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v9))
                        (coe
                           C_in'45'b_872
                           (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v9)))))
                (coe
                   du_injOf_898 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe v1) (coe v2) (coe v8))
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownSelect.SelV
d_SelV_930 a0 a1 a2 a3 a4 a5 = ()
data T_SelV_930 = C_sv_942 | C_nsv_948
-- Once.LinCore.CoreOpt.KnownSelect.selV
d_selV_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_SelV_930
d_selV_960 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_selV_960 v4 v5
du_selV_960 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_SelV_930
du_selV_960 v0 v1
  = let v2 = coe C_nsv_948 in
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
                                                                   -> coe C_sv_942
                                                                 _ -> coe v2
                                                          _ -> coe v2
                                                   _ -> coe v2
                                            _ -> coe v2
                                     _ -> coe v2
                              _ -> coe v2
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.KnownSelect.selT
d_selT_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_selT_974 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_selT_974 v4 v5 v6 v7
du_selT_974 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_selT_974 v0 v1 v2 v3
  = if coe v1
      then if coe v2
             then coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932) v3)
             else coe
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
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                          v3))
      else (if coe v2
              then coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                        v3)
              else coe
                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                     (coe
                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932) v3))
-- Once.LinCore.CoreOpt.KnownSelect.selS
d_selS_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_selS_996 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8 v9
  = du_selS_996 v4 v7 v8 v9
du_selS_996 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_selS_996 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                      -> case coe v7 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe du_selT_974 (coe v0) (coe v5) (coe v8) (coe v3))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownSelect.selR
d_selR_1020 ::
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
d_selR_1020 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_selR_1020 v2 v4 v6 v7 v8 v9 v10
du_selR_1020 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_selR_1020 v0 v1 v2 v3 v4 v5 v6
  = if coe v2
      then case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
               -> coe
                    du_selS_996 (coe v1)
                    (coe
                       du_injOf_898 (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                       (coe v3))
                    (coe
                       du_injOf_898 (coe v0)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                       (coe v4))
                    (coe v5)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.KnownSelect.pickT
d_pickT_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickT_1050 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_pickT_1050 v5 v6
du_pickT_1050 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickT_1050 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownSelect.selC
d_selC_1076 ::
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
  T_SelV_930 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_selC_1076 ~v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_selC_1076 v2 v4 v5 v6 v7 v8 v9 v10
du_selC_1076 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SelV_930 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_selC_1076 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_sv_942
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v11 v14 v15
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> coe
                           du_pickT_1050
                           (coe
                              du_selR_1020 (coe v0) (coe v16)
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_flatL_850
                                 (coe v16))
                              (coe v4) (coe v5) (coe v15)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.BoolSwap.du_isBool_884 (coe v3)))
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
      C_nsv_948
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v1)
                (coe v2))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v4 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
