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

module MAlonzo.Code.Once.LinCore.CoreOpt.Silent where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Silent._._∋[_]_
d__'8715''91'_'93'__12 a0 a1 a2 a3 = ()
-- Once.LinCore.CoreOpt.Silent._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.CoreOpt.Silent._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Silent._.Found
d_Found_776 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt.Silent.silentN
d_silentN_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_silentN_796 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v10 v13 v14
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                   (coe v5) (coe v6) (coe v13))
                (coe
                   d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v10) (coe v6) (coe v14))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v14 v15
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe
                                 d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v3) (coe v16)
                                 (coe v18) (coe v6) (coe v14))
                              (coe
                                 d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v3) (coe v17)
                                 (coe v19) (coe v6) (coe v15))
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v13 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15)
                          (coe v5) (coe v6) (coe v13))
                       (coe
                          d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v3) (coe v16)
                          (coe v5) (coe v6) (coe v14))
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v9 v11 v14 v15 v16
           -> coe
                d_silentN_796 (coe v0) (coe v1) (coe v2)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v9)
                   (coe v11) (coe v15))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v9)
                      (coe v15))
                   (coe v5))
                (coe v5) (coe v6) (coe v16)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v10 v15
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                  -> case coe v16 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v18 v19
                         -> coe
                              du_silentB_808 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154) (coe v10)
                                 (coe v19) (coe v17) (coe v5))
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_findBody_924
                                 (coe v2) (coe v6) (coe v15))
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> coe
                              d_silentN_796 (coe v0) (coe v1) (coe v2)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                                 (coe v14))
                              (coe v15) (coe v17) (coe v6) (coe v13)
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v12
           -> coe
                d_silentN_796 (coe v0) (coe v1) (coe v2)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)
                (coe v5) (coe v6) (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v13
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> coe
                       d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v14) (coe v4)
                       (coe v5) (coe v6) (coe v13)
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v13
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> coe
                       d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v15) (coe v4)
                       (coe v5) (coe v6) (coe v13)
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v13 v14
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v15) (coe v4)
                          (coe v5) (coe v6) (coe v13))
                       (coe
                          d_silentN_796 (coe v0) (coe v1) (coe v2) (coe v16) (coe v4)
                          (coe v5) (coe v6) (coe v14))
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v12
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
                  -> coe
                       d_silentN_796 (coe v0) (coe v1) (coe v2)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v13)
                          (coe v3))
                       (coe v4) (coe v5) (coe v6) (coe v12)
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v10 v14
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v15 v16
                  -> coe
                       du_silentB_808 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v10)
                          (coe v16) (coe v4) (coe v5))
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_findBody_924
                          (coe v2) (coe v6) (coe v14))
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> case coe v13 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v15 v16 v17 v18
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> case coe v13 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v15 v16 v17 v18
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> coe v8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v11
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v8
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v9
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880 (coe v9)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v12 v13
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         _ -> coe v8)
-- Once.LinCore.CoreOpt.Silent.silentB
d_silentB_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_Found_894 -> Bool
d_silentB_808 v0 v1 ~v2 ~v3 v4 ~v5 ~v6 v7
  = du_silentB_808 v0 v1 v4 v7
du_silentB_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_Found_894 -> Bool
du_silentB_808 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_found_912 v5 v6 v7 v8
                  -> case coe v7 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v15 v16 v17 v18 v19
                                -> coe
                                     d_silentN_796 (coe v0) (coe v4) (coe v5)
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                        (coe v17) (coe v18))
                                     (coe v19) (coe v6) (coe v13)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v15 v16 v17 v18 v19
                                -> coe
                                     d_silentN_796 (coe v0) (coe v4) (coe v5) (coe v17) (coe v18)
                                     (coe v19) (coe v6) (coe v13)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Silent.silent
d_silent_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_silent_960 v0 v1 v2 v3 v4
  = coe
      d_silentN_796 (coe v0) (coe (8 :: Integer)) (coe v1) (coe v2)
      (coe v3) (coe v4)
