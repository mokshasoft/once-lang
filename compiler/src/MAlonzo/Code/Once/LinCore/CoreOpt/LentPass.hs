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

module MAlonzo.Code.Once.LinCore.CoreOpt.LentPass where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.LentArm
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Lifted
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.LentPass._.Body
d_Body_34 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.LentPass._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.LentPass._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.CoreOpt.LentPass._.Hold
d_Hold_56 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.LentPass._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.LentPass._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.LentPass._.lentOn
d_lentOn_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool
d_lentOn_302 ~v0 = du_lentOn_302
du_lentOn_302 :: Bool
du_lentOn_302
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.CoreOpt.LentPass._.LAlg
d_LAlg_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LAlg_794 = erased
-- Once.LinCore.CoreOpt.LentPass.LentV
d_LentV_808 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_LentV_808 = C_lv'45'at_828 | C_lv'45'other_842
-- Once.LinCore.CoreOpt.LentPass.DV
d_DV_852 a0 a1 a2 a3 a4 a5 = ()
data T_DV_852 = C_dv'45'at_862 | C_dv'45'other_872
-- Once.LinCore.CoreOpt.LentPass.DropV
d_DropV_882 a0 a1 a2 a3 a4 a5 = ()
data T_DropV_882 = C_drop'45'at_890 | C_drop'45'other_900
-- Once.LinCore.CoreOpt.LentPass.IdV
d_IdV_910 a0 a1 a2 a3 a4 a5 = ()
data T_IdV_910 = C_id'45'at_918 | C_id'45'other_928
-- Once.LinCore.CoreOpt.LentPass.dropV
d_dropV_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_882
d_dropV_940 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_dropV_940 v5
du_dropV_940 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_882
du_dropV_940 v0
  = let v1 = coe C_drop'45'other_900 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe C_drop'45'at_890
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.idV
d_idV_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_910
d_idV_954 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_idV_954 v5
du_idV_954 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_910
du_idV_954 v0
  = let v1 = coe C_id'45'other_928 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe C_id'45'at_918
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.dvPair
d_dvPair_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DropV_882 -> T_IdV_910 -> T_DV_852
d_dvPair_974 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_dvPair_974 v9 v10
du_dvPair_974 :: T_DropV_882 -> T_IdV_910 -> T_DV_852
du_dvPair_974 v0 v1
  = case coe v0 of
      C_drop'45'at_890
        -> case coe v1 of
             C_id'45'at_918 -> coe C_dv'45'at_862
             C_id'45'other_928 -> coe C_dv'45'other_872
             _ -> MAlonzo.RTE.mazUnreachableError
      C_drop'45'other_900 -> coe C_dv'45'other_872
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.dv
d_dv_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_852
d_dv_996 ~v0 ~v1 ~v2 v3 v4 v5 = du_dv_996 v3 v4 v5
du_dv_996 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_852
du_dv_996 v0 v1 v2
  = let v3 = coe C_dv'45'other_872 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              du_dvPair_974 (coe du_dropV_940 (coe v9))
                              (coe du_idV_954 (coe v10))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.HV
d_HV_1012 a0 a1 a2 a3 a4 a5 = ()
data T_HV_1012 = C_hv'45'at_1028 | C_hv'45'other_1038
-- Once.LinCore.CoreOpt.LentPass.CV
d_CV_1048 a0 a1 a2 a3 a4 a5 = ()
data T_CV_1048 = C_cv'45'at_1064 | C_cv'45'other_1074
-- Once.LinCore.CoreOpt.LentPass.cataV
d_cataV_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1048
d_cataV_1086 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_cataV_1086 v5
du_cataV_1086 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1048
du_cataV_1086 v0
  = let v1 = coe C_cv'45'other_1074 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v2 v4 v7 v8 v9
           -> case coe v8 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
                  -> coe C_cv'45'at_1064
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.hvLend
d_hvLend_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CV_1048 -> T_HV_1012
d_hvLend_1110 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_hvLend_1110 v7
du_hvLend_1110 :: T_CV_1048 -> T_HV_1012
du_hvLend_1110 v0
  = case coe v0 of
      C_cv'45'at_1064 -> coe C_hv'45'at_1028
      C_cv'45'other_1074 -> coe C_hv'45'other_1038
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.hv
d_hv_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1012
d_hv_1130 ~v0 ~v1 ~v2 v3 v4 v5 = du_hv_1130 v3 v4 v5
du_hv_1130 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1012
du_hv_1130 v0 v1 v2
  = let v3 = coe C_hv'45'other_1038 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> coe du_hvLend_1110 (coe du_cataV_1086 (coe v8))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.KV
d_KV_1144 a0 a1 a2 a3 a4 a5 = ()
data T_KV_1144 = C_kv'45'at_1156 | C_kv'45'other_1166
-- Once.LinCore.CoreOpt.LentPass.RV
d_RV_1176 a0 a1 a2 a3 a4 a5 = ()
data T_RV_1176 = C_rv'45'at_1184 | C_rv'45'other_1194
-- Once.LinCore.CoreOpt.LentPass.BV
d_BV_1204 a0 a1 a2 a3 a4 a5 = ()
data T_BV_1204 = C_bv'45'at_1216 | C_bv'45'other_1226
-- Once.LinCore.CoreOpt.LentPass.rhoV
d_rhoV_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1176
d_rhoV_1238 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_rhoV_1238 v4 v5
du_rhoV_1238 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1176
du_rhoV_1238 v0 v1
  = let v2 = coe C_rv'45'other_1194 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v5 v6
                  -> coe C_rv'45'at_1184
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.liftV
d_liftV_1252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1204
d_liftV_1252 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftV_1252 v5
du_liftV_1252 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1204
du_liftV_1252 v0
  = let v1 = coe C_bv'45'other_1226 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5
           -> coe C_bv'45'at_1216
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.kvComp
d_kvComp_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RV_1176 -> T_BV_1204 -> T_KV_1144
d_kvComp_1272 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_kvComp_1272 v8 v9
du_kvComp_1272 :: T_RV_1176 -> T_BV_1204 -> T_KV_1144
du_kvComp_1272 v0 v1
  = case coe v0 of
      C_rv'45'at_1184
        -> case coe v1 of
             C_bv'45'at_1216 -> coe C_kv'45'at_1156
             C_bv'45'other_1226 -> coe C_kv'45'other_1166
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rv'45'other_1194 -> coe C_kv'45'other_1166
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.kv
d_kv_1296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1144
d_kv_1296 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_kv_1296 v4 v5
du_kv_1296 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1144
du_kv_1296 v0 v1
  = let v2 = coe C_kv'45'other_1166 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_kvComp_1272 (coe du_rhoV_1238 (coe v0) (coe v7))
                (coe du_liftV_1252 (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.GV
d_GV_1312 a0 a1 a2 a3 a4 a5 = ()
data T_GV_1312 = C_gv'45'at_1332 | C_gv'45'other_1342
-- Once.LinCore.CoreOpt.LentPass.gvComp
d_gvComp_1358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_HV_1012 -> T_KV_1144 -> T_GV_1312
d_gvComp_1358 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_gvComp_1358 v8 v9
du_gvComp_1358 :: T_HV_1012 -> T_KV_1144 -> T_GV_1312
du_gvComp_1358 v0 v1
  = case coe v0 of
      C_hv'45'at_1028
        -> case coe v1 of
             C_kv'45'at_1156 -> coe C_gv'45'at_1332
             C_kv'45'other_1166 -> coe C_gv'45'other_1342
             _ -> MAlonzo.RTE.mazUnreachableError
      C_hv'45'other_1038 -> coe C_gv'45'other_1342
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.gv
d_gv_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1312
d_gv_1394 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_gv_1394 v4 v5
du_gv_1394 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1312
du_gv_1394 v0 v1
  = let v2 = coe C_gv'45'other_1342 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_gvComp_1358 (coe du_hv_1130 (coe v4) (coe v0) (coe v7))
                (coe du_kv_1296 (coe v4) (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.lentVOf
d_lentVOf_1416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DV_852 -> T_GV_1312 -> T_LentV_808
d_lentVOf_1416 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_lentVOf_1416 v8 v9
du_lentVOf_1416 :: T_DV_852 -> T_GV_1312 -> T_LentV_808
du_lentVOf_1416 v0 v1
  = case coe v0 of
      C_dv'45'at_862
        -> case coe v1 of
             C_gv'45'at_1332 -> coe C_lv'45'at_828
             C_gv'45'other_1342 -> coe C_lv'45'other_842
             _ -> MAlonzo.RTE.mazUnreachableError
      C_dv'45'other_872 -> coe C_lv'45'other_842
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentV
d_lentV_1450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_808
d_lentV_1450 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_lentV_1450 v4 v5 v6 v7
du_lentV_1450 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_808
du_lentV_1450 v0 v1 v2 v3
  = coe
      du_lentVOf_1416 (coe du_dv_996 (coe v0) (coe v1) (coe v2))
      (coe du_gv_1394 (coe v0) (coe v3))
-- Once.LinCore.CoreOpt.LentPass.lentComp
d_lentComp_1472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_808 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentComp_1472 v0 v1 ~v2 v3 v4 ~v5 v6 v7 v8 v9
  = du_lentComp_1472 v0 v1 v3 v4 v6 v7 v8 v9
du_lentComp_1472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_808 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lentComp_1472 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_lv'45'at_828
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
                      -> case coe v19 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v24 v25
                             -> case coe v22 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v30
                                    -> case coe v30 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v31 v33 v36 v37 v38
                                           -> case coe v23 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v40 v43 v44
                                                  -> case coe v44 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v48
                                                         -> coe
                                                              MAlonzo.Code.Once.LinCore.CoreOpt.LentArm.du_lentAt_1074
                                                              (coe v0) (coe v1) (coe v31) (coe v2)
                                                              (coe v24) (coe v17) (coe v4) (coe v36)
                                                              (coe v38) (coe v48)
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_lv'45'other_842
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v3 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentTm
d_lentTm_1498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentTm_1498 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
        -> coe
             du_lentComp_1472 (coe v0) (coe v1) (coe v3) (coe v8) (coe v5)
             (coe
                d_lentTm_1498 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                (coe v11))
             (coe
                d_lentTm_1498 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                (coe v12))
             (coe
                du_lentV_1450 (coe v8) (coe v4)
                (coe
                   d_lentTm_1498 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                   (coe v11))
                (coe
                   d_lentTm_1498 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                   (coe v12)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_lentTm_1498
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v5) (coe v12))
                           (d_lentTm_1498
                              (coe v0) (coe v1) (coe v2) (coe v15) (coe v17) (coe v5) (coe v13))
                    _ -> coe v6
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_lentTm_1498
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1498
                       (coe v0) (coe v1) (coe v2) (coe v14) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13 v14
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13
             (d_lentTm_1498
                (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v7) (coe v9)
                   (coe v13))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v7)
                      (coe v13))
                   (coe v4))
                (coe v4) (coe v5) (coe v14))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                           (d_lentTm_1498
                              (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                                 (coe v12))
                              (coe v13) (coe v15) (coe v5) (coe v11))
                    _ -> coe v6
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
             (d_lentTm_1498
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v5) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_lentTm_1498
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_lentTm_1498
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v11 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_lentTm_1498
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1498
                       (coe v0) (coe v1) (coe v14) (coe v3) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_lentTm_1498
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v11)
                          (coe v2))
                       (coe v3) (coe v4) (coe v5) (coe v10))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lam'8242'_1266
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1498 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'8242'_1154
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1498 (coe v0) (coe v1) (coe v3) (coe v16) (coe v17)
                       (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'7580''8242'_1210
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1498 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_iter'8242'_1314
             (coe v2) (coe v3) (coe v4) (coe v10) (coe v11)
             (coe
                d_lentTm_1498 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v5) (coe v10))
      _ -> coe v6
-- Once.LinCore.CoreOpt.LentPass.lentBody
d_lentBody_1586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
d_lentBody_1586 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v5 v6 v7 v8 v9
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_body1P_1580 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1498 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v3) (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_996
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v6)
                       (coe
                          d_lentTm_1498 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                             (coe v8))
                          (coe v9) (coe v3) (coe v14)))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_bodyωP_1610 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1498 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                       (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_996 (coe v7)
                       (coe v8) (coe v9) (coe v6)
                       (coe
                          d_lentTm_1498 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                          (coe v14)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentDefs
d_lentDefs_1606 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
d_lentDefs_1606 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578
                    (d_lentDefs_1606 (coe v0) (coe v7) (coe v5))
                    (d_lentBody_1586
                       (coe v0) (coe v7) (coe v8)
                       (coe d_lentDefs_1606 (coe v0) (coe v7) (coe v5)) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
