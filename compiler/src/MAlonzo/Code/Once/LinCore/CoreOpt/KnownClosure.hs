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
import qualified MAlonzo.Code.Agda.Builtin.Sigma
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
-- Once.LinCore.CoreOpt.KnownClosure._.LTm
d_LTm_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_74 = erased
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
-- Once.LinCore.CoreOpt.KnownClosure.tailBranchFree
d_tailBranchFree_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_tailBranchFree_860 ~v0 ~v1 v2 v3 v4 v5
  = du_tailBranchFree_860 v2 v3 v4 v5
du_tailBranchFree_860 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_tailBranchFree_860 v0 v1 v2 v3
  = let v4
          = coe du_branchFree_822 (coe v0) (coe v1) (coe v2) (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_tailBranchFree_860 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_branchFree_822 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_tailBranchFree_860 (coe v0) (coe v11) (coe v2) (coe v9))
                       (coe du_tailBranchFree_860 (coe v0) (coe v12) (coe v2) (coe v10))
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownClosure.At
d_At_872 a0 = ()
data T_At_872
  = C_at'45'call_874 | C_at'45'tail_876 | C_at'45'fuse_878
-- Once.LinCore.CoreOpt.KnownClosure.branchOk
d_branchOk_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_branchOk_888 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_branchOk_888 v2 v3 v4 v5 v6
du_branchOk_888 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_branchOk_888 v0 v1 v2 v3 v4
  = case coe v3 of
      C_at'45'call_874
        -> coe du_branchFree_822 (coe v0) (coe v1) (coe v2) (coe v4)
      C_at'45'tail_876
        -> coe du_tailBranchFree_860 (coe v0) (coe v1) (coe v2) (coe v4)
      C_at'45'fuse_878 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.kcC
d_kcC_912 ::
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
d_kcC_912 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 = du_kcC_912 v7
du_kcC_912 :: Bool -> Maybe T_Kc_766
du_kcC_912 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_kc'45'c_784)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.KnownClosure.kcL
d_kcL_938 ::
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
d_kcL_938 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 = du_kcL_938 v7
du_kcL_938 :: Bool -> Maybe T_Kc_766
du_kcL_938 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_kc'45'l_798)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.KnownClosure.kcAt
d_kcAt_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Kc_766
d_kcAt_958 ~v0 ~v1 ~v2 v3 v4 v5 v6 = du_kcAt_958 v3 v4 v5 v6
du_kcAt_958 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Kc_766
du_kcAt_958 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du_kcL_938
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_flatL_800 (coe v0))
                          (coe
                             du_branchOk_888 (coe v0) (coe v14) (coe v15) (coe v2) (coe v10)))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du_kcC_912
                       (coe
                          du_branchOk_888
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                             (coe v14))
                          (coe v15) (coe v2) (coe v10))
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownClosure.bodyTm
d_bodyTm_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_766 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_bodyTm_992 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_bodyTm_992 v3 v6 v7 v8
du_bodyTm_992 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_766 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_bodyTm_992 v0 v1 v2 v3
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
-- Once.LinCore.CoreOpt.KnownClosure.En
d_En_1006 a0 a1 a2 a3 a4 = ()
data T_En_1006
  = C_en'45'id_1014 |
    C_en'45'tm_1020 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownClosure.enTm
d_enTm_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_En_1006 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_enTm_1030 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_enTm_1030 v5
du_enTm_1030 ::
  T_En_1006 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_enTm_1030 v0
  = case coe v0 of
      C_en'45'id_1014
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C_en'45'tm_1020 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.enAfter
d_enAfter_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_En_1006 -> T_En_1006
d_enAfter_1044 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_enAfter_1044 v4 v6 v7
du_enAfter_1044 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_En_1006 -> T_En_1006
du_enAfter_1044 v0 v1 v2
  = case coe v2 of
      C_en'45'id_1014 -> coe C_en'45'tm_1020 v1
      C_en'45'tm_1020 v5
        -> coe
             C_en'45'tm_1020
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v5 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.enB
d_enB_1060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_En_1006 -> T_En_1006
d_enB_1060 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_enB_1060 v5
du_enB_1060 :: T_En_1006 -> T_En_1006
du_enB_1060 v0
  = case coe v0 of
      C_en'45'id_1014 -> coe C_en'45'id_1014
      C_en'45'tm_1020 v3
        -> coe
             C_en'45'tm_1020
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Pos
d_Pos_1064 a0 a1 a2 = ()
data T_Pos_1064
  = C_here_1068 | C_pl_1076 T_Pos_1064 | C_pr_1084 T_Pos_1064
-- Once.LinCore.CoreOpt.KnownClosure.put
d_put_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Pos_1064 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_put_1090 ~v0 v1 ~v2 v3 v4 = du_put_1090 v1 v3 v4
du_put_1090 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Pos_1064 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_put_1090 v0 v1 v2
  = case coe v1 of
      C_here_1068 -> coe v2
      C_pl_1076 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                    (coe du_put_1090 (coe v7) (coe v6) (coe v2)) (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pr_1084 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                    (coe du_put_1090 (coe v8) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Pl
d_Pl_1116 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_Pl_1116
  = C_pl'45'id_1128 |
    C_pl'45''8728'_1148 T_Pos_1064 T_Pl_1116 T_Pl_1116 |
    C_pl'45''8855'l_1168 T_Pl_1116 | C_pl'45''8855'r_1188 T_Pl_1116 |
    C_pl'45'a'8321'_1200 | C_pl'45'a'8322'_1212 |
    C_pl'45'a'8323'_1224 | C_pl'45'a'8315''8321'_1236 |
    C_pl'45'a'8315''8322'_1248 | C_pl'45'a'8315''8323'_1260 |
    C_pl'45'sl_1270 | C_pl'45'sr_1280 | C_pl'45'ρ_1288 |
    C_pl'45'ρ'8315'_1296 | C_pl'45'λ_1304 | C_pl'45'λ'8315'_1312 |
    C_pl'45'b_1326 T_Pl_1116
-- Once.LinCore.CoreOpt.KnownClosure.plTm
d_plTm_1346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Pos_1064 ->
  T_Pl_1116 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_plTm_1346 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_plTm_1346 v3 v4 v6 v7 v8 v9 v10
du_plTm_1346 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Pos_1064 ->
  T_Pl_1116 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_plTm_1346 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_pl'45'id_1128
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C_pl'45''8728'_1148 v14 v16 v17
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe du_put_1090 (coe v19) (coe v14) (coe v6))
                    (coe
                       du_plTm_1346 (coe v19) (coe v1) (coe v22) (coe v3) (coe v14)
                       (coe v16) (coe v6))
                    (coe
                       du_plTm_1346 (coe v0) (coe v19) (coe v23) (coe v14) (coe v4)
                       (coe v17) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pl'45''8855'l_1168 v15
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v3 of
                                  C_pl_1076 v31
                                    -> case coe v4 of
                                         C_pl_1076 v35
                                           -> coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                (coe
                                                   du_plTm_1346 (coe v17) (coe v19) (coe v26)
                                                   (coe v31) (coe v35) (coe v15) (coe v6))
                                                v27
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pl'45''8855'r_1188 v16
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v3 of
                                  C_pr_1084 v31
                                    -> case coe v4 of
                                         C_pr_1084 v35
                                           -> coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                v26
                                                (coe
                                                   du_plTm_1346 (coe v18) (coe v20) (coe v27)
                                                   (coe v31) (coe v35) (coe v16) (coe v6))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pl'45'a'8321'_1200
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
      C_pl'45'a'8322'_1212
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
      C_pl'45'a'8323'_1224
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
      C_pl'45'a'8315''8321'_1236
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
      C_pl'45'a'8315''8322'_1248
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
      C_pl'45'a'8315''8323'_1260
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
      C_pl'45'sl_1270
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
      C_pl'45'sr_1280
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
      C_pl'45'ρ_1288
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
      C_pl'45'ρ'8315'_1296
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
      C_pl'45'λ_1304
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
      C_pl'45'λ'8315'_1312
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
      C_pl'45'b_1326 v13
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                    (coe
                       du_plTm_1346 (coe v0) (coe v1) (coe v17) (coe v3) (coe v4)
                       (coe v13) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.PlAt
d_PlAt_1406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Pos_1064 -> ()
d_PlAt_1406 = erased
-- Once.LinCore.CoreOpt.KnownClosure.plC
d_plC_1436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Pos_1064 ->
  T_Pl_1116 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plC_1436 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 ~v11 v12
  = du_plC_1436 v9 v10 v12
du_plC_1436 ::
  T_Pos_1064 ->
  T_Pl_1116 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plC_1436 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                       (coe C_pl'45''8728'_1148 v0 v1 v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.plL
d_plL_1470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plL_1470 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11
  = du_plL_1470 v10
du_plL_1470 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plL_1470 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pl_1076 v2)
                       (coe C_pl'45''8855'l_1168 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.plR
d_plR_1500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plR_1500 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_plR_1500 v11
du_plR_1500 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plR_1500 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pr_1084 v2)
                       (coe C_pl'45''8855'r_1188 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.plB
d_plB_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plB_1524 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_plB_1524 v8
du_plB_1524 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plB_1524 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                       (coe C_pl'45'b_1326 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.pl?
d_pl'63'_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pl'63'_1544 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                   (coe C_pl'45'id_1128))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v10 v13 v14
           -> coe
                du_plComp_1564 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                (coe v5) (coe v14)
                (coe
                   d_pl'63'_1544 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                   (coe v5) (coe v13) (coe v7))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v14 v15
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                         -> case coe v7 of
                              C_pl_1076 v23
                                -> coe
                                     du_plL_1470
                                     (coe
                                        d_pl'63'_1544 (coe v0) (coe v1) (coe v2) (coe v16) (coe v18)
                                        (coe v5) (coe v14) (coe v23))
                              C_pr_1084 v23
                                -> coe
                                     du_plR_1500
                                     (coe
                                        d_pl'63'_1544 (coe v0) (coe v1) (coe v2) (coe v17) (coe v19)
                                        (coe v5) (coe v15) (coe v23))
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pl_1076 v7)
                   (coe C_pl'45'ρ_1288))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v7 of
                       C_pl_1076 v16
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v16)
                                 (coe C_pl'45'ρ'8315'_1296))
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pr_1084 v7)
                   (coe C_pl'45'λ_1304))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v7 of
                       C_pr_1084 v16
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v16)
                                 (coe C_pl'45'λ'8315'_1312))
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> case coe v13 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                                -> case coe v18 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                       -> case coe v7 of
                                            C_pl_1076 v24
                                              -> coe
                                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe C_pl_1076 (coe C_pl_1076 v24))
                                                      (coe C_pl'45'a'8321'_1200))
                                            C_pr_1084 v24
                                              -> case coe v24 of
                                                   C_pl_1076 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pl_1076 (coe C_pr_1084 v28))
                                                             (coe C_pl'45'a'8322'_1212))
                                                   C_pr_1084 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pr_1084 v28)
                                                             (coe C_pl'45'a'8323'_1224))
                                                   _ -> coe v8
                                            _ -> coe v8
                                     _ -> coe v8
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> case coe v14 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                                -> case coe v17 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                       -> case coe v7 of
                                            C_pl_1076 v24
                                              -> case coe v24 of
                                                   C_pl_1076 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pl_1076 v28)
                                                             (coe C_pl'45'a'8315''8321'_1236))
                                                   C_pr_1084 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pr_1084 (coe C_pl_1076 v28))
                                                             (coe C_pl'45'a'8315''8322'_1248))
                                                   _ -> coe v8
                                            C_pr_1084 v24
                                              -> coe
                                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe C_pr_1084 (coe C_pr_1084 v24))
                                                      (coe C_pl'45'a'8315''8323'_1260))
                                            _ -> coe v8
                                     _ -> coe v8
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> case coe v7 of
                              C_pl_1076 v19
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe C_pr_1084 v19) (coe C_pl'45'sl_1270))
                              C_pr_1084 v19
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe C_pl_1076 v19) (coe C_pl'45'sr_1280))
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v12
           -> coe
                du_plB_1524
                (coe
                   d_pl'63'_1544 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v5) (coe v12) (coe v7))
         _ -> coe v8)
-- Once.LinCore.CoreOpt.KnownClosure.plComp
d_plComp_1564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plComp_1564 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_plComp_1564 v0 v1 v2 v3 v4 v6 v8 v10
du_plComp_1564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plComp_1564 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_plC_1436 (coe v9) (coe v10)
                    (coe
                       d_pl'63'_1544 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v6) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Fd
d_Fd_1640 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_Fd_1640
  = C_fd'45'k_1652 T_Kc_766 | C_fd'45'f_1668 T_Fd_1640 |
    C_fd'45'g_1686 T_Pos_1064 T_Pl_1116 T_Fd_1640 |
    C_fd'45'l_1704 T_Fd_1640 | C_fd'45'r_1722 T_Fd_1640 |
    C_fd'45'b_1734 T_Fd_1640
-- Once.LinCore.CoreOpt.KnownClosure.fdX
d_fdX_1750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Fd_1640 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_fdX_1750 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8
  = du_fdX_1750 v3 v4 v6 v7 v8
du_fdX_1750 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Fd_1640 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_fdX_1750 v0 v1 v2 v3 v4
  = case coe v4 of
      C_fd'45'k_1652 v8 -> coe v0
      C_fd'45'f_1668 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14 v17 v18
               -> coe du_fdX_1750 (coe v14) (coe v1) (coe v17) (coe v3) (coe v11)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1686 v12 v13 v14
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v16 v19 v20
               -> coe du_fdX_1750 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1704 v12
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pl_1076 v28
                                    -> coe
                                         du_fdX_1750 (coe v14) (coe v16) (coe v23) (coe v28)
                                         (coe v12)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1722 v13
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pr_1084 v28
                                    -> coe
                                         du_fdX_1750 (coe v15) (coe v17) (coe v24) (coe v28)
                                         (coe v13)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1734 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
               -> coe du_fdX_1750 (coe v0) (coe v1) (coe v14) (coe v3) (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdRest
d_fdRest_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 -> T_Fd_1640 -> T_En_1006
d_fdRest_1790 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8
  = du_fdRest_1790 v3 v4 v6 v7 v8
du_fdRest_1790 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 -> T_Fd_1640 -> T_En_1006
du_fdRest_1790 v0 v1 v2 v3 v4
  = case coe v4 of
      C_fd'45'k_1652 v8 -> coe C_en'45'id_1014
      C_fd'45'f_1668 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14 v17 v18
               -> coe
                    du_enAfter_1044 (coe v14) (coe v18)
                    (coe
                       du_fdRest_1790 (coe v14) (coe v1) (coe v17) (coe v3) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1686 v12 v13 v14
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v16 v19 v20
               -> coe
                    C_en'45'tm_1020
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                       (coe
                          du_put_1090 (coe v16) (coe v12)
                          (coe du_fdX_1750 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14)))
                       (coe
                          du_plTm_1346 (coe v16) (coe v1) (coe v19) (coe v3) (coe v12)
                          (coe v13)
                          (coe du_fdX_1750 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14)))
                       (coe
                          du_enTm_1030
                          (coe
                             du_fdRest_1790 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14))))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1704 v12
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pl_1076 v28
                                    -> coe
                                         C_en'45'tm_1020
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                            (coe
                                               du_enTm_1030
                                               (coe
                                                  du_fdRest_1790 (coe v14) (coe v16) (coe v23)
                                                  (coe v28) (coe v12)))
                                            v24)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1722 v13
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pr_1084 v28
                                    -> coe
                                         C_en'45'tm_1020
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                            v23
                                            (coe
                                               du_enTm_1030
                                               (coe
                                                  du_fdRest_1790 (coe v15) (coe v17) (coe v24)
                                                  (coe v28) (coe v13))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1734 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
               -> coe
                    du_enB_1060
                    (coe du_fdRest_1790 (coe v0) (coe v1) (coe v14) (coe v3) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdBody
d_fdBody_1832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Fd_1640 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_fdBody_1832 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 v10
  = du_fdBody_1832 v3 v4 v5 v6 v7 v8 v9 v10
du_fdBody_1832 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Fd_1640 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_fdBody_1832 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_fd'45'k_1652 v11
        -> coe
             du_bodyTm_992
             (coe
                du_fdX_1750 (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v2)
                   (coe v3) (coe v4))
                (coe v5) (coe C_here_1068) (coe C_fd'45'k_1652 v11))
             (coe v4) (coe v5) (coe v11)
      C_fd'45'f_1668 v14
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v17 v20 v21
               -> coe
                    du_fdBody_1832 (coe v17) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v20) (coe v6) (coe v14)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1686 v15 v16 v17
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
               -> coe
                    du_fdBody_1832 (coe v0) (coe v19) (coe v2) (coe v3) (coe v4)
                    (coe v23) (coe v15) (coe v17)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1704 v15
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v5 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v6 of
                                  C_pl_1076 v31
                                    -> coe
                                         du_fdBody_1832 (coe v17) (coe v19) (coe v2) (coe v3)
                                         (coe v4) (coe v26) (coe v31) (coe v15)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1722 v16
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v5 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v6 of
                                  C_pr_1084 v31
                                    -> coe
                                         du_fdBody_1832 (coe v18) (coe v20) (coe v2) (coe v3)
                                         (coe v4) (coe v27) (coe v31) (coe v16)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1734 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                    (coe
                       du_fdBody_1832 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v17) (coe v6) (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.kcOne
d_kcOne_1868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_766 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_kcOne_1868 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_kcOne_1868 v3 v6 v7 v8
du_kcOne_1868 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_766 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_kcOne_1868 v0 v1 v2 v3
  = case coe v3 of
      C_kc'45'c_784
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v15 v16
               -> coe v15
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
-- Once.LinCore.CoreOpt.KnownClosure.fdOne
d_fdOne_1898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Fd_1640 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_fdOne_1898 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8 v9 v10
  = du_fdOne_1898 v3 v4 v7 v8 v9 v10
du_fdOne_1898 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Fd_1640 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_fdOne_1898 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_fd'45'k_1652 v9
        -> coe du_kcOne_1868 (coe v0) (coe v2) (coe v3) (coe v9)
      C_fd'45'f_1668 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v15 v18 v19
               -> coe
                    du_fdOne_1898 (coe v15) (coe v1) (coe v2) (coe v18) (coe v4)
                    (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1686 v13 v14 v15
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v17 v20 v21
               -> coe
                    du_fdOne_1898 (coe v0) (coe v17) (coe v2) (coe v21) (coe v13)
                    (coe v15)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1704 v13
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v24 v25
                             -> case coe v4 of
                                  C_pl_1076 v29
                                    -> coe
                                         du_fdOne_1898 (coe v15) (coe v17) (coe v2) (coe v24)
                                         (coe v29) (coe v13)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1722 v14
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v24 v25
                             -> case coe v4 of
                                  C_pr_1084 v29
                                    -> coe
                                         du_fdOne_1898 (coe v16) (coe v18) (coe v2) (coe v25)
                                         (coe v29) (coe v14)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1734 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v15
               -> coe
                    du_fdOne_1898 (coe v0) (coe v1) (coe v2) (coe v15) (coe v4)
                    (coe v11)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdK
d_fdK_1930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Kc_766 -> Maybe T_Fd_1640
d_fdK_1930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_fdK_1930 v6
du_fdK_1930 :: Maybe T_Kc_766 -> Maybe T_Fd_1640
du_fdK_1930 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'k_1652 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdF
d_fdF_1952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  Maybe T_Fd_1640 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Fd_1640
d_fdF_1952 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10
  = du_fdF_1952 v9
du_fdF_1952 :: Maybe T_Fd_1640 -> Maybe T_Fd_1640
du_fdF_1952 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'f_1668 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdG
d_fdG_1980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  T_Pos_1064 -> T_Pl_1116 -> Maybe T_Fd_1640 -> Maybe T_Fd_1640
d_fdG_1980 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_fdG_1980 v10 v11 v12
du_fdG_1980 ::
  T_Pos_1064 -> T_Pl_1116 -> Maybe T_Fd_1640 -> Maybe T_Fd_1640
du_fdG_1980 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_fd'45'g_1686 v0 v1 v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdL
d_fdL_2008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  Maybe T_Fd_1640 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Fd_1640
d_fdL_2008 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11
  = du_fdL_2008 v10
du_fdL_2008 :: Maybe T_Fd_1640 -> Maybe T_Fd_1640
du_fdL_2008 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'l_1704 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdR
d_fdR_2036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Fd_1640 -> Maybe T_Fd_1640
d_fdR_2036 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_fdR_2036 v11
du_fdR_2036 :: Maybe T_Fd_1640 -> Maybe T_Fd_1640
du_fdR_2036 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'r_1722 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdB
d_fdB_2058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 -> Maybe T_Fd_1640 -> Maybe T_Fd_1640
d_fdB_2058 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_fdB_2058 v8
du_fdB_2058 :: Maybe T_Fd_1640 -> Maybe T_Fd_1640
du_fdB_2058 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'b_1734 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.orM
d_orM_2064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_2064 ~v0 ~v1 v2 v3 = du_orM_2064 v2 v3
du_orM_2064 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_2064 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fd?
d_fd'63'_2086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 -> Maybe T_Fd_1640
d_fd'63'_2086 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      C_here_1068
        -> coe
             du_orM_2064
             (coe
                du_fdK_1930 (coe du_kcAt_958 (coe v3) (coe v4) (coe v6) (coe v7)))
             (coe
                d_fdS_2102 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v4)
                (coe v6) (coe v7) (coe C_here_1068))
      C_pl_1076 v12
        -> coe
             d_fdS_2102 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe C_pl_1076 v12)
      C_pr_1084 v12
        -> coe
             d_fdS_2102 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe C_pr_1084 v12)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdS
d_fdS_2102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 -> Maybe T_Fd_1640
d_fdS_2102 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = let v9 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v11 v14 v15
           -> coe
                du_orM_2064
                (coe
                   du_fdF_1952
                   (coe
                      d_fd'63'_2086 (coe v0) (coe v1) (coe v2) (coe v11) (coe v4)
                      (coe v5) (coe v6) (coe v14) (coe v8)))
                (coe
                   du_fdM_2122 (coe v0) (coe v1) (coe v2) (coe v3) (coe v11) (coe v5)
                   (coe v6) (coe v15)
                   (coe
                      d_pl'63'_1544 (coe v0) (coe v1) (coe v2) (coe v11) (coe v4)
                      (coe v5) (coe v14) (coe v8)))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v15 v16
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                         -> case coe v8 of
                              C_pl_1076 v24
                                -> coe
                                     du_fdL_2008
                                     (coe
                                        d_fd'63'_2086 (coe v0) (coe v1) (coe v2) (coe v17) (coe v19)
                                        (coe v5) (coe v6) (coe v15) (coe v24))
                              C_pr_1084 v24
                                -> coe
                                     du_fdR_2036
                                     (coe
                                        d_fd'63'_2086 (coe v0) (coe v1) (coe v2) (coe v18) (coe v20)
                                        (coe v5) (coe v6) (coe v16) (coe v24))
                              _ -> coe v9
                       _ -> coe v9
                _ -> coe v9
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v13
           -> coe
                du_fdB_2058
                (coe
                   d_fd'63'_2086 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v5) (coe v6) (coe v13) (coe v8))
         _ -> coe v9)
-- Once.LinCore.CoreOpt.KnownClosure.fdM
d_fdM_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1064 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Fd_1640
d_fdM_2122 v0 v1 v2 v3 v4 ~v5 v6 v7 ~v8 v9 ~v10 v11
  = du_fdM_2122 v0 v1 v2 v3 v4 v6 v7 v9 v11
du_fdM_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Fd_1640
du_fdM_2122 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_fdG_1980 (coe v10) (coe v11)
                    (coe
                       d_fd'63'_2086 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v6) (coe v7) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Lv
d_Lv_2188 a0 a1 a2 = ()
data T_Lv_2188 = C_lv'45'id_2192 | C_lv'45'one_2196
-- Once.LinCore.CoreOpt.KnownClosure.atLv
d_atLv_2208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_atLv_2208 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_atLv_2208 v6 v7
du_atLv_2208 ::
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_atLv_2208 v0 v1
  = case coe v0 of
      C_lv'45'id_2192 -> coe v1
      C_lv'45'one_2196
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Ev
d_Ev_2226 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
data T_Ev_2226
  = C_ev'45'0_2246 T_Fd_1640 | C_ev'45''8728'_2266 T_Ev_2226 |
    C_ev'45'b_2282 T_Ev_2226
-- Once.LinCore.CoreOpt.KnownClosure.betaE
d_betaE_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Ev_2226 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_betaE_2302 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_betaE_2302 v4 v5 v6 v7 v8 v9 v10
du_betaE_2302 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Ev_2226 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_betaE_2302 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C_ev'45'0_2246 v14
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v15 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                              (coe
                                 du_fdX_1750 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                       (coe v18) (coe v19) (coe v2))
                                    (coe v19))
                                 (coe v5) (coe C_pl_1076 (coe C_here_1068)) (coe v14))
                              (coe v19))
                           (coe
                              du_fdBody_1832 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v18)
                                    (coe v19) (coe v2))
                                 (coe v19))
                              (coe v18) (coe v19) (coe v2) (coe v5)
                              (coe C_pl_1076 (coe C_here_1068)) (coe v14))
                           (coe
                              du_enTm_1030
                              (coe
                                 du_fdRest_1790 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                       (coe v18) (coe v19) (coe v2))
                                    (coe v19))
                                 (coe v5) (coe C_pl_1076 (coe C_here_1068)) (coe v14)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ev'45''8728'_2266 v16
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v18 v21 v22
               -> coe
                    du_betaE_2302 (coe v0) (coe v18) (coe v2) (coe v3) (coe v21)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
                       (coe du_atLv_2208 (coe v3) (coe v22)) v5)
                    (coe v16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ev'45'b_2282 v14
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v18
               -> coe
                    du_betaE_2302 (coe v0) (coe v1) (coe v2) (coe C_lv'45'one_2196)
                    (coe v18) (coe v5) (coe v14)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.ev0
d_ev0_2328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Fd_1640 -> Maybe T_Ev_2226
d_ev0_2328 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_ev0_2328 v10
du_ev0_2328 :: Maybe T_Fd_1640 -> Maybe T_Ev_2226
du_ev0_2328 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_ev'45'0_2246 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.ev∘
d_ev'8728'_2354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Ev_2226 -> Maybe T_Ev_2226
d_ev'8728'_2354 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                v12
  = du_ev'8728'_2354 v12
du_ev'8728'_2354 :: Maybe T_Ev_2226 -> Maybe T_Ev_2226
du_ev'8728'_2354 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_ev'45''8728'_2266 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.evB
d_evB_2376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Ev_2226 -> Maybe T_Ev_2226
d_evB_2376 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_evB_2376 v10
du_evB_2376 :: Maybe T_Ev_2226 -> Maybe T_Ev_2226
du_evB_2376 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_ev'45'b_2282 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.evAt
d_evAt_2398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Ev_2226
d_evAt_2398 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_evAt_2398 v0 v1 v2 v4 v5 v6 v7 v8 v9 v10
du_evAt_2398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_872 ->
  T_Lv_2188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Ev_2226
du_evAt_2398 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v8 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v12 v15 v16
           -> coe
                du_ev'8728'_2354
                (coe
                   du_evAt_2398 (coe v0) (coe v1) (coe v2) (coe v3) (coe v12) (coe v5)
                   (coe v6) (coe v7) (coe v15)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
                      (coe du_atLv_2208 (coe v7) (coe v16)) v9))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
           -> coe
                du_evB_2376
                (coe
                   du_evAt_2398 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe C_lv'45'one_2196) (coe v14) (coe v9))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                  -> case coe v15 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
                         -> coe
                              du_ev0_2328
                              (coe
                                 d_fd'63'_2086 (coe v0) (coe v1) (coe v2) (coe v3)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                       (coe v18) (coe v19) (coe v5))
                                    (coe v19))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v18)
                                    (coe v19) (coe v5))
                                 (coe v6) (coe v9) (coe C_pl_1076 (coe C_here_1068)))
                       _ -> coe v10
                _ -> coe v10
         _ -> coe v10)
