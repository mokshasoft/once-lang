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

module MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.KnownClosure._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.KnownClosure._.Gd
d_Gd_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_52 = erased
-- Once.LinCore.CoreOpt.KnownClosure._.Kd
d_Kd_62 a0 = ()
-- Once.LinCore.CoreOpt.KnownClosure._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.KnownClosure._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.KnownClosure.Kc
d_Kc_766 a0 a1 a2 a3 a4 a5 = ()
data T_Kc_766 = C_kc'45'c_784 | C_kc'45'l_798
-- Once.LinCore.CoreOpt.KnownClosure.flatL
d_flatL_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_flatL_800 ~v0 v1 = du_flatL_800 v1
du_flatL_800 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_flatL_800 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_flatL_800 (coe v2)) (coe du_flatL_800 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_flatL_800 (coe v2)) (coe du_flatL_800 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.KnownClosure.branchFree
d_branchFree_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_branchFree_822 ~v0 ~v1 v2 v3 v4 v5
  = du_branchFree_822 v2 v3 v4 v5
du_branchFree_822 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_branchFree_822 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_branchFree_822 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_branchFree_822 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe du_branchFree_822 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_branchFree_822 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v9
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> coe
                              du_branchFree_822
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v10))
                              (coe v11) (coe v13) (coe v9)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_branchFree_822
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                (coe v2) (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_branchFree_822 (coe v10) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_branchFree_822 (coe v11) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                  -> coe
                       du_branchFree_822
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                          (coe v0))
                       (coe v1) (coe v2) (coe v8)
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownClosure.kcC
d_kcC_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> Maybe T_Kc_766
d_kcC_868 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 = du_kcC_868 v7
du_kcC_868 :: Bool -> Maybe T_Kc_766
du_kcC_868 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_kc'45'c_784)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.KnownClosure.kcL
d_kcL_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> Maybe T_Kc_766
d_kcL_894 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 = du_kcL_894 v7
du_kcL_894 :: Bool -> Maybe T_Kc_766
du_kcL_894 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_kc'45'l_798)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.KnownClosure.kc?
d_kc'63'_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Kc_766
d_kc'63'_914 ~v0 ~v1 ~v2 v3 v4 v5 = du_kc'63'_914 v3 v4 v5
du_kc'63'_914 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Kc_766
du_kc'63'_914 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe
                       du_kcL_894
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_flatL_800 (coe v0))
                          (coe du_branchFree_822 (coe v0) (coe v13) (coe v14) (coe v9)))
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe
                       du_kcC_868
                       (coe
                          du_branchFree_822
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                             (coe v13))
                          (coe v14) (coe v9))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownClosure.bodyTm
d_bodyTm_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_766 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_bodyTm_942 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_bodyTm_942 v3 v6 v7 v8
du_bodyTm_942 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_766 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_bodyTm_942 v0 v1 v2 v3
  = case coe v3 of
      C_kc'45'c_784
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v15 v16
               -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v15
             _ -> MAlonzo.RTE.mazUnreachableError
      C_kc'45'l_798
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v15 v16
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                          (coe v1))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v15)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Cs
d_Cs_960 a0 a1 a2 a3 a4 a5 = ()
data T_Cs_960
  = C_cs'45'0_972 T_Kc_766 | C_cs'45''8728'_984 T_Cs_960
-- Once.LinCore.CoreOpt.KnownClosure.En
d_En_990 a0 a1 a2 a3 a4 = ()
data T_En_990
  = C_en'45'id_998 |
    C_en'45'tm_1004 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownClosure.enTm
d_enTm_1014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_En_990 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_enTm_1014 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_enTm_1014 v5
du_enTm_1014 ::
  T_En_990 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_enTm_1014 v0
  = case coe v0 of
      C_en'45'id_998
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C_en'45'tm_1004 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.enAfter
d_enAfter_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_En_990 -> T_En_990
d_enAfter_1028 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_enAfter_1028 v4 v6 v7
du_enAfter_1028 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_En_990 -> T_En_990
du_enAfter_1028 v0 v1 v2
  = case coe v2 of
      C_en'45'id_998 -> coe C_en'45'tm_1004 v1
      C_en'45'tm_1004 v5
        -> coe
             C_en'45'tm_1004
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v1 v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.bodyAt
d_bodyAt_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Cs_960 ->
  T_En_990 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_bodyAt_1054 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8 v9 v10 v11 v12
  = du_bodyAt_1054 v4 v7 v8 v9 v10 v11 v12
du_bodyAt_1054 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Cs_960 ->
  T_En_990 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_bodyAt_1054 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      C_cs'45'0_972 v10
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                (coe v1))
             (coe du_bodyTm_942 (coe v0) (coe v2) (coe v3) (coe v10))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                (coe du_enTm_1014 (coe v5)) v6)
      C_cs'45''8728'_984 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14 v17 v18
               -> coe
                    du_bodyAt_1054 (coe v14) (coe v1) (coe v2) (coe v17) (coe v11)
                    (coe du_enAfter_1028 (coe v0) (coe v18) (coe v5)) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Bq
d_Bq_1078 a0 a1 a2 a3 a4 a5 = ()
data T_Bq_1078 = C_bq'45'c_1096 T_Cs_960 | C_bq'45's_1108 T_Bq_1078
-- Once.LinCore.CoreOpt.KnownClosure.cs0
d_cs0_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Kc_766 -> Maybe T_Cs_960
d_cs0_1120 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_cs0_1120 v6
du_cs0_1120 :: Maybe T_Kc_766 -> Maybe T_Cs_960
du_cs0_1120 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_cs'45'0_972 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.csAfter
d_csAfter_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Cs_960 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Cs_960
d_csAfter_1138 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8
  = du_csAfter_1138 v7
du_csAfter_1138 :: Maybe T_Cs_960 -> Maybe T_Cs_960
du_csAfter_1138 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_cs'45''8728'_984 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.withC
d_withC_1162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Cs_960 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Bq_1078
d_withC_1162 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9
  = du_withC_1162 v8
du_withC_1162 :: Maybe T_Cs_960 -> Maybe T_Bq_1078
du_withC_1162 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_bq'45'c_1096 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.after
d_after_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Bq_1078 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Bq_1078
d_after_1184 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 = du_after_1184 v7
du_after_1184 :: Maybe T_Bq_1078 -> Maybe T_Bq_1078
du_after_1184 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_bq'45's_1108 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.cs?
d_cs'63'_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Cs_960
d_cs'63'_1202 ~v0 ~v1 ~v2 v3 v4 v5 = du_cs'63'_1202 v3 v4 v5
du_cs'63'_1202 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Cs_960
du_cs'63'_1202 v0 v1 v2
  = let v3
          = coe du_cs0_1120 (coe du_kc'63'_914 (coe v0) (coe v1) (coe v2)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
           -> coe
                du_csAfter_1138 (coe du_cs'63'_1202 (coe v5) (coe v1) (coe v8))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownClosure.bq?
d_bq'63'_1220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Bq_1078
d_bq'63'_1220 ~v0 ~v1 ~v2 v3 v4 v5 = du_bq'63'_1220 v3 v4 v5
du_bq'63'_1220 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Bq_1078
du_bq'63'_1220 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
           -> coe
                du_after_1184 (coe du_bq'63'_1220 (coe v5) (coe v1) (coe v8))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              du_withC_1162 (coe du_cs'63'_1202 (coe v11) (coe v13) (coe v9))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.KnownClosure.betaTm
d_betaTm_1246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Bq_1078 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_betaTm_1246 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_betaTm_1246 v3 v5 v6 v7 v8
du_betaTm_1246 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Bq_1078 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_betaTm_1246 v0 v1 v2 v3 v4
  = case coe v4 of
      C_bq'45'c_1096 v10
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v19 v20
                      -> coe
                           du_bodyAt_1054 (coe v12) (coe v1) (coe v2) (coe v19) (coe v10)
                           (coe C_en'45'id_998) (coe v20)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bq'45's_1108 v9
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v12 v15 v16
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v12
                    (coe du_betaTm_1246 (coe v12) (coe v1) (coe v2) (coe v15) (coe v9))
                    v16
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.evK
d_evK_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Bq_1078 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_evK_1270 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_evK_1270 v3 v4 v5 v6 v7 v8
du_evK_1270 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Bq_1078 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_evK_1270 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe du_betaTm_1246 (coe v0) (coe v2) (coe v3) (coe v4) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v1)
                   (coe v2) (coe v3))
                (coe v2))
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176) v4
      _ -> MAlonzo.RTE.mazUnreachableError
