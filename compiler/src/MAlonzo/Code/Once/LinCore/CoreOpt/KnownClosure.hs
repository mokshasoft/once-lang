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
import qualified MAlonzo.Code.Once.LinCore.Core.BoolSwap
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
d_Kc_788 a0 a1 a2 a3 a4 a5 = ()
data T_Kc_788
  = C_kc'45'c_806 | C_kc'45'l_820 |
    C_kc'45'loop_834 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownClosure.flatL
d_flatL_836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_flatL_836 ~v0 v1 = du_flatL_836 v1
du_flatL_836 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_flatL_836 v0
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
                (coe du_flatL_836 (coe v2)) (coe du_flatL_836 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_flatL_836 (coe v2)) (coe du_flatL_836 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.KnownClosure.branchFree
d_branchFree_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_branchFree_858 ~v0 ~v1 v2 v3 v4 v5
  = du_branchFree_858 v2 v3 v4 v5
du_branchFree_858 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_branchFree_858 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_branchFree_858 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_branchFree_858 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe du_branchFree_858 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_branchFree_858 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Once.LinCore.Core.BoolSwap.du_isSwap_908
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.BoolSwap.du_swapV_882 (coe v11)
                          (coe v12) (coe v2) (coe v9) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v9
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> coe
                              du_branchFree_858
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v10))
                              (coe v11) (coe v13) (coe v9)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_branchFree_858
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                (coe v2) (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_branchFree_858 (coe v10) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_branchFree_858 (coe v11) (coe v1) (coe v2) (coe v9)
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
                       du_branchFree_858
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                          (coe v0))
                       (coe v1) (coe v2) (coe v8)
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownClosure.tailBranchFree
d_tailBranchFree_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_tailBranchFree_896 ~v0 ~v1 v2 v3 v4 v5
  = du_tailBranchFree_896 v2 v3 v4 v5
du_tailBranchFree_896 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_tailBranchFree_896 v0 v1 v2 v3
  = let v4
          = coe du_branchFree_858 (coe v0) (coe v1) (coe v2) (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_tailBranchFree_896 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_branchFree_858 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_tailBranchFree_896 (coe v0) (coe v11) (coe v2) (coe v9))
                       (coe du_tailBranchFree_896 (coe v0) (coe v12) (coe v2) (coe v10))
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownClosure.At
d_At_908 a0 = ()
data T_At_908
  = C_at'45'call_910 | C_at'45'tail_912 | C_at'45'fuse_914 |
    C_at'45'acc_916
-- Once.LinCore.CoreOpt.KnownClosure.branchOk
d_branchOk_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_908 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_branchOk_926 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_branchOk_926 v2 v3 v4 v5 v6
du_branchOk_926 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_908 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
du_branchOk_926 v0 v1 v2 v3 v4
  = case coe v3 of
      C_at'45'call_910
        -> coe du_branchFree_858 (coe v0) (coe v1) (coe v2) (coe v4)
      C_at'45'tail_912
        -> coe du_tailBranchFree_896 (coe v0) (coe v1) (coe v2) (coe v4)
      C_at'45'fuse_914 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_at'45'acc_916 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.flatOk
d_flatOk_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_At_908 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_flatOk_936 ~v0 v1 v2 = du_flatOk_936 v1 v2
du_flatOk_936 ::
  T_At_908 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_flatOk_936 v0 v1
  = case coe v0 of
      C_at'45'call_910 -> coe du_flatL_836 (coe v1)
      C_at'45'tail_912 -> coe du_flatL_836 (coe v1)
      C_at'45'fuse_914 -> coe du_flatL_836 (coe v1)
      C_at'45'acc_916 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.kcC
d_kcC_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> Maybe T_Kc_788
d_kcC_962 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 = du_kcC_962 v7
du_kcC_962 :: Bool -> Maybe T_Kc_788
du_kcC_962 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_kc'45'c_806)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.KnownClosure.kcL
d_kcL_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> Maybe T_Kc_788
d_kcL_988 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 = du_kcL_988 v7
du_kcL_988 :: Bool -> Maybe T_Kc_788
du_kcL_988 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_kc'45'l_820)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.KnownClosure.kcAt
d_kcAt_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_908 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Kc_788
d_kcAt_1008 ~v0 ~v1 ~v2 v3 v4 v5 v6 = du_kcAt_1008 v3 v4 v5 v6
du_kcAt_1008 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_908 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Kc_788
du_kcAt_1008 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du_kcL_988
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_flatOk_936 (coe v2) (coe v0))
                          (coe
                             du_branchOk_926 (coe v0) (coe v14) (coe v15) (coe v2) (coe v10)))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du_kcC_962
                       (coe
                          du_branchOk_926
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                             (coe v14))
                          (coe v15) (coe v2) (coe v10))
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.KnownClosure.bodyTm
d_bodyTm_1042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_788 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_bodyTm_1042 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_bodyTm_1042 v3 v6 v7 v8
du_bodyTm_1042 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_788 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_bodyTm_1042 v0 v1 v2 v3
  = case coe v3 of
      C_kc'45'c_806
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v15 v16
               -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v15
             _ -> MAlonzo.RTE.mazUnreachableError
      C_kc'45'l_820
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
      C_kc'45'loop_834 v9
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.En
d_En_1060 a0 a1 a2 a3 a4 = ()
data T_En_1060
  = C_en'45'id_1068 |
    C_en'45'tm_1074 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
-- Once.LinCore.CoreOpt.KnownClosure.enTm
d_enTm_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_En_1060 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_enTm_1084 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_enTm_1084 v5
du_enTm_1084 ::
  T_En_1060 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_enTm_1084 v0
  = case coe v0 of
      C_en'45'id_1068
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C_en'45'tm_1074 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.enAfter
d_enAfter_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_En_1060 -> T_En_1060
d_enAfter_1098 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_enAfter_1098 v4 v6 v7
du_enAfter_1098 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_En_1060 -> T_En_1060
du_enAfter_1098 v0 v1 v2
  = case coe v2 of
      C_en'45'id_1068 -> coe C_en'45'tm_1074 v1
      C_en'45'tm_1074 v5
        -> coe
             C_en'45'tm_1074
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v5 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.enB
d_enB_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_En_1060 -> T_En_1060
d_enB_1114 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_enB_1114 v5
du_enB_1114 :: T_En_1060 -> T_En_1060
du_enB_1114 v0
  = case coe v0 of
      C_en'45'id_1068 -> coe C_en'45'id_1068
      C_en'45'tm_1074 v3
        -> coe
             C_en'45'tm_1074
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Pos
d_Pos_1118 a0 a1 a2 = ()
data T_Pos_1118
  = C_here_1122 | C_pl_1130 T_Pos_1118 | C_pr_1138 T_Pos_1118
-- Once.LinCore.CoreOpt.KnownClosure.put
d_put_1144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Pos_1118 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_put_1144 ~v0 v1 ~v2 v3 v4 = du_put_1144 v1 v3 v4
du_put_1144 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Pos_1118 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_put_1144 v0 v1 v2
  = case coe v1 of
      C_here_1122 -> coe v2
      C_pl_1130 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                    (coe du_put_1144 (coe v7) (coe v6) (coe v2)) (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pr_1138 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                    (coe du_put_1144 (coe v8) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Pl
d_Pl_1170 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_Pl_1170
  = C_pl'45'id_1182 |
    C_pl'45''8728'_1202 T_Pos_1118 T_Pl_1170 T_Pl_1170 |
    C_pl'45''8855'l_1222 T_Pl_1170 | C_pl'45''8855'r_1242 T_Pl_1170 |
    C_pl'45'a'8321'_1254 | C_pl'45'a'8322'_1266 |
    C_pl'45'a'8323'_1278 | C_pl'45'a'8315''8321'_1290 |
    C_pl'45'a'8315''8322'_1302 | C_pl'45'a'8315''8323'_1314 |
    C_pl'45'sl_1324 | C_pl'45'sr_1334 | C_pl'45'ρ_1342 |
    C_pl'45'ρ'8315'_1350 | C_pl'45'λ_1358 | C_pl'45'λ'8315'_1366 |
    C_pl'45'b_1380 T_Pl_1170
-- Once.LinCore.CoreOpt.KnownClosure.plTm
d_plTm_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Pos_1118 ->
  T_Pl_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_plTm_1400 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_plTm_1400 v3 v4 v6 v7 v8 v9 v10
du_plTm_1400 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Pos_1118 ->
  T_Pl_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_plTm_1400 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_pl'45'id_1182
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C_pl'45''8728'_1202 v14 v16 v17
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                    (coe du_put_1144 (coe v19) (coe v14) (coe v6))
                    (coe
                       du_plTm_1400 (coe v19) (coe v1) (coe v22) (coe v3) (coe v14)
                       (coe v16) (coe v6))
                    (coe
                       du_plTm_1400 (coe v0) (coe v19) (coe v23) (coe v14) (coe v4)
                       (coe v17) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pl'45''8855'l_1222 v15
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v3 of
                                  C_pl_1130 v31
                                    -> case coe v4 of
                                         C_pl_1130 v35
                                           -> coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                (coe
                                                   du_plTm_1400 (coe v17) (coe v19) (coe v26)
                                                   (coe v31) (coe v35) (coe v15) (coe v6))
                                                v27
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pl'45''8855'r_1242 v16
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v3 of
                                  C_pr_1138 v31
                                    -> case coe v4 of
                                         C_pr_1138 v35
                                           -> coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                v26
                                                (coe
                                                   du_plTm_1400 (coe v18) (coe v20) (coe v27)
                                                   (coe v31) (coe v35) (coe v16) (coe v6))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_pl'45'a'8321'_1254
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
      C_pl'45'a'8322'_1266
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
      C_pl'45'a'8323'_1278
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
      C_pl'45'a'8315''8321'_1290
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
      C_pl'45'a'8315''8322'_1302
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
      C_pl'45'a'8315''8323'_1314
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
      C_pl'45'sl_1324
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
      C_pl'45'sr_1334
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
      C_pl'45'ρ_1342
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
      C_pl'45'ρ'8315'_1350
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
      C_pl'45'λ_1358
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
      C_pl'45'λ'8315'_1366
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
      C_pl'45'b_1380 v13
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                    (coe
                       du_plTm_1400 (coe v0) (coe v1) (coe v17) (coe v3) (coe v4)
                       (coe v13) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.PlAt
d_PlAt_1460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Pos_1118 -> ()
d_PlAt_1460 = erased
-- Once.LinCore.CoreOpt.KnownClosure.plC
d_plC_1490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Pos_1118 ->
  T_Pl_1170 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plC_1490 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 ~v11 v12
  = du_plC_1490 v9 v10 v12
du_plC_1490 ::
  T_Pos_1118 ->
  T_Pl_1170 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plC_1490 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                       (coe C_pl'45''8728'_1202 v0 v1 v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.plL
d_plL_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plL_1524 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11
  = du_plL_1524 v10
du_plL_1524 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plL_1524 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pl_1130 v2)
                       (coe C_pl'45''8855'l_1222 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.plR
d_plR_1554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plR_1554 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_plR_1554 v11
du_plR_1554 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plR_1554 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pr_1138 v2)
                       (coe C_pl'45''8855'r_1242 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.plB
d_plB_1578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plB_1578 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_plB_1578 v8
du_plB_1578 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plB_1578 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                       (coe C_pl'45'b_1380 v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.pl?
d_pl'63'_1598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pl'63'_1598 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                   (coe C_pl'45'id_1182))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v10 v13 v14
           -> coe
                du_plComp_1618 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                (coe v5) (coe v14)
                (coe
                   d_pl'63'_1598 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                   (coe v5) (coe v13) (coe v7))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v14 v15
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                         -> case coe v7 of
                              C_pl_1130 v23
                                -> coe
                                     du_plL_1524
                                     (coe
                                        d_pl'63'_1598 (coe v0) (coe v1) (coe v2) (coe v16) (coe v18)
                                        (coe v5) (coe v14) (coe v23))
                              C_pr_1138 v23
                                -> coe
                                     du_plR_1554
                                     (coe
                                        d_pl'63'_1598 (coe v0) (coe v1) (coe v2) (coe v17) (coe v19)
                                        (coe v5) (coe v15) (coe v23))
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pl_1130 v7)
                   (coe C_pl'45'ρ_1342))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v7 of
                       C_pl_1130 v16
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v16)
                                 (coe C_pl'45'ρ'8315'_1350))
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_pr_1138 v7)
                   (coe C_pl'45'λ_1358))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v7 of
                       C_pr_1138 v16
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v16)
                                 (coe C_pl'45'λ'8315'_1366))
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
                                            C_pl_1130 v24
                                              -> coe
                                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe C_pl_1130 (coe C_pl_1130 v24))
                                                      (coe C_pl'45'a'8321'_1254))
                                            C_pr_1138 v24
                                              -> case coe v24 of
                                                   C_pl_1130 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pl_1130 (coe C_pr_1138 v28))
                                                             (coe C_pl'45'a'8322'_1266))
                                                   C_pr_1138 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pr_1138 v28)
                                                             (coe C_pl'45'a'8323'_1278))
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
                                            C_pl_1130 v24
                                              -> case coe v24 of
                                                   C_pl_1130 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pl_1130 v28)
                                                             (coe C_pl'45'a'8315''8321'_1290))
                                                   C_pr_1138 v28
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                             (coe C_pr_1138 (coe C_pl_1130 v28))
                                                             (coe C_pl'45'a'8315''8322'_1302))
                                                   _ -> coe v8
                                            C_pr_1138 v24
                                              -> coe
                                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe C_pr_1138 (coe C_pr_1138 v24))
                                                      (coe C_pl'45'a'8315''8323'_1314))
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
                              C_pl_1130 v19
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe C_pr_1138 v19) (coe C_pl'45'sl_1324))
                              C_pr_1138 v19
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe C_pl_1130 v19) (coe C_pl'45'sr_1334))
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v12
           -> coe
                du_plB_1578
                (coe
                   d_pl'63'_1598 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v5) (coe v12) (coe v7))
         _ -> coe v8)
-- Once.LinCore.CoreOpt.KnownClosure.plComp
d_plComp_1618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plComp_1618 v0 v1 v2 v3 v4 ~v5 v6 ~v7 v8 ~v9 v10
  = du_plComp_1618 v0 v1 v2 v3 v4 v6 v8 v10
du_plComp_1618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plComp_1618 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_plC_1490 (coe v9) (coe v10)
                    (coe
                       d_pl'63'_1598 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v6) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Fd
d_Fd_1694 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_Fd_1694
  = C_fd'45'k_1706 T_Kc_788 | C_fd'45'f_1722 T_Fd_1694 |
    C_fd'45'g_1740 T_Pos_1118 T_Pl_1170 T_Fd_1694 |
    C_fd'45'l_1758 T_Fd_1694 | C_fd'45'r_1776 T_Fd_1694 |
    C_fd'45'b_1788 T_Fd_1694
-- Once.LinCore.CoreOpt.KnownClosure.fdX
d_fdX_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Fd_1694 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_fdX_1804 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8
  = du_fdX_1804 v3 v4 v6 v7 v8
du_fdX_1804 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Fd_1694 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_fdX_1804 v0 v1 v2 v3 v4
  = case coe v4 of
      C_fd'45'k_1706 v8 -> coe v0
      C_fd'45'f_1722 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14 v17 v18
               -> coe du_fdX_1804 (coe v14) (coe v1) (coe v17) (coe v3) (coe v11)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1740 v12 v13 v14
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v16 v19 v20
               -> coe du_fdX_1804 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1758 v12
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pl_1130 v28
                                    -> coe
                                         du_fdX_1804 (coe v14) (coe v16) (coe v23) (coe v28)
                                         (coe v12)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1776 v13
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pr_1138 v28
                                    -> coe
                                         du_fdX_1804 (coe v15) (coe v17) (coe v24) (coe v28)
                                         (coe v13)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1788 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
               -> coe du_fdX_1804 (coe v0) (coe v1) (coe v14) (coe v3) (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdRest
d_fdRest_1844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 -> T_Fd_1694 -> T_En_1060
d_fdRest_1844 ~v0 ~v1 ~v2 v3 v4 ~v5 v6 v7 v8
  = du_fdRest_1844 v3 v4 v6 v7 v8
du_fdRest_1844 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 -> T_Fd_1694 -> T_En_1060
du_fdRest_1844 v0 v1 v2 v3 v4
  = case coe v4 of
      C_fd'45'k_1706 v8 -> coe C_en'45'id_1068
      C_fd'45'f_1722 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14 v17 v18
               -> coe
                    du_enAfter_1098 (coe v14) (coe v18)
                    (coe
                       du_fdRest_1844 (coe v14) (coe v1) (coe v17) (coe v3) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1740 v12 v13 v14
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v16 v19 v20
               -> coe
                    C_en'45'tm_1074
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                       (coe
                          du_put_1144 (coe v16) (coe v12)
                          (coe du_fdX_1804 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14)))
                       (coe
                          du_plTm_1400 (coe v16) (coe v1) (coe v19) (coe v3) (coe v12)
                          (coe v13)
                          (coe du_fdX_1804 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14)))
                       (coe
                          du_enTm_1084
                          (coe
                             du_fdRest_1844 (coe v0) (coe v16) (coe v20) (coe v12) (coe v14))))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1758 v12
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pl_1130 v28
                                    -> coe
                                         C_en'45'tm_1074
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                            (coe
                                               du_enTm_1084
                                               (coe
                                                  du_fdRest_1844 (coe v14) (coe v16) (coe v23)
                                                  (coe v28) (coe v12)))
                                            v24)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1776 v13
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v23 v24
                             -> case coe v3 of
                                  C_pr_1138 v28
                                    -> coe
                                         C_en'45'tm_1074
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                            v23
                                            (coe
                                               du_enTm_1084
                                               (coe
                                                  du_fdRest_1844 (coe v15) (coe v17) (coe v24)
                                                  (coe v28) (coe v13))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1788 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
               -> coe
                    du_enB_1114
                    (coe du_fdRest_1844 (coe v0) (coe v1) (coe v14) (coe v3) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdBody
d_fdBody_1886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Fd_1694 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_fdBody_1886 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 v10
  = du_fdBody_1886 v3 v4 v5 v6 v7 v8 v9 v10
du_fdBody_1886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Fd_1694 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_fdBody_1886 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_fd'45'k_1706 v11
        -> coe
             du_bodyTm_1042
             (coe
                du_fdX_1804 (coe v0)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v2)
                   (coe v3) (coe v4))
                (coe v5) (coe C_here_1122) (coe C_fd'45'k_1706 v11))
             (coe v4) (coe v5) (coe v11)
      C_fd'45'f_1722 v14
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v17 v20 v21
               -> coe
                    du_fdBody_1886 (coe v17) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v20) (coe v6) (coe v14)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1740 v15 v16 v17
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
               -> coe
                    du_fdBody_1886 (coe v0) (coe v19) (coe v2) (coe v3) (coe v4)
                    (coe v23) (coe v15) (coe v17)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1758 v15
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v5 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v6 of
                                  C_pl_1130 v31
                                    -> coe
                                         du_fdBody_1886 (coe v17) (coe v19) (coe v2) (coe v3)
                                         (coe v4) (coe v26) (coe v31) (coe v15)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1776 v16
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v5 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v26 v27
                             -> case coe v6 of
                                  C_pr_1138 v31
                                    -> coe
                                         du_fdBody_1886 (coe v18) (coe v20) (coe v2) (coe v3)
                                         (coe v4) (coe v27) (coe v31) (coe v16)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1788 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
                    (coe
                       du_fdBody_1886 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v17) (coe v6) (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.kcOne
d_kcOne_1922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_788 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_kcOne_1922 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_kcOne_1922 v3 v6 v7 v8
du_kcOne_1922 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Kc_788 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_kcOne_1922 v0 v1 v2 v3
  = case coe v3 of
      C_kc'45'c_806
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v15 v16
               -> coe v15
             _ -> MAlonzo.RTE.mazUnreachableError
      C_kc'45'l_820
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
      C_kc'45'loop_834 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdOne
d_fdOne_1956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Fd_1694 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_fdOne_1956 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8 v9 v10
  = du_fdOne_1956 v3 v4 v7 v8 v9 v10
du_fdOne_1956 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Fd_1694 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_fdOne_1956 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_fd'45'k_1706 v9
        -> coe du_kcOne_1922 (coe v0) (coe v2) (coe v3) (coe v9)
      C_fd'45'f_1722 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v15 v18 v19
               -> coe
                    du_fdOne_1956 (coe v15) (coe v1) (coe v2) (coe v18) (coe v4)
                    (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'g_1740 v13 v14 v15
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v17 v20 v21
               -> coe
                    du_fdOne_1956 (coe v0) (coe v17) (coe v2) (coe v21) (coe v13)
                    (coe v15)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'l_1758 v13
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v24 v25
                             -> case coe v4 of
                                  C_pl_1130 v29
                                    -> coe
                                         du_fdOne_1956 (coe v15) (coe v17) (coe v2) (coe v24)
                                         (coe v29) (coe v13)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'r_1776 v14
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v24 v25
                             -> case coe v4 of
                                  C_pr_1138 v29
                                    -> coe
                                         du_fdOne_1956 (coe v16) (coe v18) (coe v2) (coe v25)
                                         (coe v29) (coe v14)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_fd'45'b_1788 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v15
               -> coe
                    du_fdOne_1956 (coe v0) (coe v1) (coe v2) (coe v15) (coe v4)
                    (coe v11)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdK
d_fdK_1988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Kc_788 -> Maybe T_Fd_1694
d_fdK_1988 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_fdK_1988 v6
du_fdK_1988 :: Maybe T_Kc_788 -> Maybe T_Fd_1694
du_fdK_1988 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'k_1706 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdF
d_fdF_2010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  Maybe T_Fd_1694 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Fd_1694
d_fdF_2010 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10
  = du_fdF_2010 v9
du_fdF_2010 :: Maybe T_Fd_1694 -> Maybe T_Fd_1694
du_fdF_2010 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'f_1722 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdG
d_fdG_2038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  T_Pos_1118 -> T_Pl_1170 -> Maybe T_Fd_1694 -> Maybe T_Fd_1694
d_fdG_2038 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12
  = du_fdG_2038 v10 v11 v12
du_fdG_2038 ::
  T_Pos_1118 -> T_Pl_1170 -> Maybe T_Fd_1694 -> Maybe T_Fd_1694
du_fdG_2038 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_fd'45'g_1740 v0 v1 v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdL
d_fdL_2066 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  Maybe T_Fd_1694 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Fd_1694
d_fdL_2066 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11
  = du_fdL_2066 v10
du_fdL_2066 :: Maybe T_Fd_1694 -> Maybe T_Fd_1694
du_fdL_2066 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'l_1758 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdR
d_fdR_2094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Fd_1694 -> Maybe T_Fd_1694
d_fdR_2094 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_fdR_2094 v11
du_fdR_2094 :: Maybe T_Fd_1694 -> Maybe T_Fd_1694
du_fdR_2094 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'r_1776 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdB
d_fdB_2116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 -> Maybe T_Fd_1694 -> Maybe T_Fd_1694
d_fdB_2116 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_fdB_2116 v8
du_fdB_2116 :: Maybe T_Fd_1694 -> Maybe T_Fd_1694
du_fdB_2116 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_fd'45'b_1788 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.orM
d_orM_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_2122 ~v0 ~v1 v2 v3 = du_orM_2122 v2 v3
du_orM_2122 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_2122 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Leaf
d_Leaf_2130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 -> ()
d_Leaf_2130 = erased
-- Once.LinCore.CoreOpt.KnownClosure.fdW?
d_fdW'63'_2156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   Maybe T_Kc_788) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 -> Maybe T_Fd_1694
d_fdW'63'_2156 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      C_here_1122
        -> coe
             du_orM_2122 (coe du_fdK_1988 (coe v6 v2 v3 v4 v7))
             (coe
                d_fdS_2172 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v4)
                (coe v6) (coe v7) (coe C_here_1122))
      C_pl_1130 v12
        -> coe
             d_fdS_2172 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe C_pl_1130 v12)
      C_pr_1138 v12
        -> coe
             d_fdS_2172 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe C_pr_1138 v12)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fdS
d_fdS_2172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   Maybe T_Kc_788) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 -> Maybe T_Fd_1694
d_fdS_2172 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = let v9 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v11 v14 v15
           -> coe
                du_orM_2122
                (coe
                   du_fdF_2010
                   (coe
                      d_fdW'63'_2156 (coe v0) (coe v1) (coe v2) (coe v11) (coe v4)
                      (coe v5) (coe v6) (coe v14) (coe v8)))
                (coe
                   du_fdM_2192 (coe v0) (coe v1) (coe v2) (coe v3) (coe v11) (coe v5)
                   (coe v6) (coe v15)
                   (coe
                      d_pl'63'_1598 (coe v0) (coe v1) (coe v2) (coe v11) (coe v4)
                      (coe v5) (coe v14) (coe v8)))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v15 v16
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                         -> case coe v8 of
                              C_pl_1130 v24
                                -> coe
                                     du_fdL_2066
                                     (coe
                                        d_fdW'63'_2156 (coe v0) (coe v1) (coe v2) (coe v17)
                                        (coe v19) (coe v5) (coe v6) (coe v15) (coe v24))
                              C_pr_1138 v24
                                -> coe
                                     du_fdR_2094
                                     (coe
                                        d_fdW'63'_2156 (coe v0) (coe v1) (coe v2) (coe v18)
                                        (coe v20) (coe v5) (coe v6) (coe v16) (coe v24))
                              _ -> coe v9
                       _ -> coe v9
                _ -> coe v9
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v13
           -> coe
                du_fdB_2116
                (coe
                   d_fdW'63'_2156 (coe v0) (coe v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                   (coe v4) (coe v5) (coe v6) (coe v13) (coe v8))
         _ -> coe v9)
-- Once.LinCore.CoreOpt.KnownClosure.fdM
d_fdM_2192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   Maybe T_Kc_788) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Fd_1694
d_fdM_2192 v0 v1 v2 v3 v4 ~v5 v6 v7 ~v8 v9 ~v10 v11
  = du_fdM_2192 v0 v1 v2 v3 v4 v6 v7 v9 v11
du_fdM_2192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   Maybe T_Kc_788) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Fd_1694
du_fdM_2192 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_fdG_2038 (coe v10) (coe v11)
                    (coe
                       d_fdW'63'_2156 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5) (coe v6) (coe v7) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.fd?
d_fd'63'_2272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_908 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Pos_1118 -> Maybe T_Fd_1694
d_fd'63'_2272 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      d_fdW'63'_2156 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5)
      (coe
         (\ v9 v10 v11 -> coe du_kcAt_1008 (coe v10) (coe v11) (coe v6)))
      (coe v7) (coe v8)
-- Once.LinCore.CoreOpt.KnownClosure.Lv
d_Lv_2282 a0 a1 a2 = ()
data T_Lv_2282 = C_lv'45'id_2286 | C_lv'45'one_2290
-- Once.LinCore.CoreOpt.KnownClosure.atLv
d_atLv_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_atLv_2302 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_atLv_2302 v6 v7
du_atLv_2302 ::
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_atLv_2302 v0 v1
  = case coe v0 of
      C_lv'45'id_2286 -> coe v1
      C_lv'45'one_2290
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.Ev
d_Ev_2320 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
data T_Ev_2320
  = C_ev'45'0_2340 T_Fd_1694 | C_ev'45''8728'_2360 T_Ev_2320 |
    C_ev'45'b_2376 T_Ev_2320
-- Once.LinCore.CoreOpt.KnownClosure.betaE
d_betaE_2396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Ev_2320 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_betaE_2396 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_betaE_2396 v4 v5 v6 v7 v8 v9 v10
du_betaE_2396 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_Ev_2320 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_betaE_2396 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C_ev'45'0_2340 v14
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v15 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                              (coe
                                 du_fdX_1804 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                       (coe v18) (coe v19) (coe v2))
                                    (coe v19))
                                 (coe v5) (coe C_pl_1130 (coe C_here_1122)) (coe v14))
                              (coe v19))
                           (coe
                              du_fdBody_1886 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v18)
                                    (coe v19) (coe v2))
                                 (coe v19))
                              (coe v18) (coe v19) (coe v2) (coe v5)
                              (coe C_pl_1130 (coe C_here_1122)) (coe v14))
                           (coe
                              du_enTm_1084
                              (coe
                                 du_fdRest_1844 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                       (coe v18) (coe v19) (coe v2))
                                    (coe v19))
                                 (coe v5) (coe C_pl_1130 (coe C_here_1122)) (coe v14)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ev'45''8728'_2360 v16
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v18 v21 v22
               -> coe
                    du_betaE_2396 (coe v0) (coe v18) (coe v2) (coe v3) (coe v21)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
                       (coe du_atLv_2302 (coe v3) (coe v22)) v5)
                    (coe v16)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ev'45'b_2376 v14
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v18
               -> coe
                    du_betaE_2396 (coe v0) (coe v1) (coe v2) (coe C_lv'45'one_2290)
                    (coe v18) (coe v5) (coe v14)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.ev0
d_ev0_2422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Fd_1694 -> Maybe T_Ev_2320
d_ev0_2422 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_ev0_2422 v10
du_ev0_2422 :: Maybe T_Fd_1694 -> Maybe T_Ev_2320
du_ev0_2422 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_ev'45'0_2340 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.ev∘
d_ev'8728'_2448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Ev_2320 -> Maybe T_Ev_2320
d_ev'8728'_2448 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                v12
  = du_ev'8728'_2448 v12
du_ev'8728'_2448 :: Maybe T_Ev_2320 -> Maybe T_Ev_2320
du_ev'8728'_2448 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_ev'45''8728'_2360 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.evB
d_evB_2470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Ev_2320 -> Maybe T_Ev_2320
d_evB_2470 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_evB_2470 v10
du_evB_2470 :: Maybe T_Ev_2320 -> Maybe T_Ev_2320
du_evB_2470 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_ev'45'b_2376 v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KnownClosure.evW
d_evW_2492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   Maybe T_Kc_788) ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Ev_2320
d_evW_2492 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_evW_2492 v0 v1 v2 v4 v5 v6 v7 v8 v9 v10
du_evW_2492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   Maybe T_Kc_788) ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Ev_2320
du_evW_2492 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v8 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v12 v15 v16
           -> coe
                du_ev'8728'_2448
                (coe
                   du_evW_2492 (coe v0) (coe v1) (coe v2) (coe v3) (coe v12) (coe v5)
                   (coe v6) (coe v7) (coe v15)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
                      (coe du_atLv_2302 (coe v7) (coe v16)) v9))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v14
           -> coe
                du_evB_2470
                (coe
                   du_evW_2492 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe C_lv'45'one_2290) (coe v14) (coe v9))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                  -> case coe v15 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
                         -> coe
                              du_ev0_2422
                              (coe
                                 d_fdW'63'_2156 (coe v0) (coe v1) (coe v2) (coe v3)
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
                                 (coe v6) (coe v9) (coe C_pl_1130 (coe C_here_1122)))
                       _ -> coe v10
                _ -> coe v10
         _ -> coe v10)
-- Once.LinCore.CoreOpt.KnownClosure.evAt
d_evAt_2544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_908 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Ev_2320
d_evAt_2544 v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10
  = du_evAt_2544 v0 v1 v2 v4 v5 v6 v7 v8 v9 v10
du_evAt_2544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_At_908 ->
  T_Lv_2282 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Ev_2320
du_evAt_2544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      du_evW_2492 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         (\ v10 v11 v12 -> coe du_kcAt_1008 (coe v11) (coe v12) (coe v6)))
      (coe v7) (coe v8) (coe v9)
