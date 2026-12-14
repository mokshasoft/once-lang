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
d_lentOn_296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool
d_lentOn_296 ~v0 = du_lentOn_296
du_lentOn_296 :: Bool
du_lentOn_296
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.CoreOpt.LentPass._.LAlg
d_LAlg_782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LAlg_782 = erased
-- Once.LinCore.CoreOpt.LentPass.LentV
d_LentV_796 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_LentV_796 = C_lv'45'at_816 | C_lv'45'other_830
-- Once.LinCore.CoreOpt.LentPass.DV
d_DV_840 a0 a1 a2 a3 a4 a5 = ()
data T_DV_840 = C_dv'45'at_850 | C_dv'45'other_860
-- Once.LinCore.CoreOpt.LentPass.DropV
d_DropV_870 a0 a1 a2 a3 a4 a5 = ()
data T_DropV_870 = C_drop'45'at_878 | C_drop'45'other_888
-- Once.LinCore.CoreOpt.LentPass.IdV
d_IdV_898 a0 a1 a2 a3 a4 a5 = ()
data T_IdV_898 = C_id'45'at_906 | C_id'45'other_916
-- Once.LinCore.CoreOpt.LentPass.dropV
d_dropV_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_870
d_dropV_928 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_dropV_928 v5
du_dropV_928 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_870
du_dropV_928 v0
  = let v1 = coe C_drop'45'other_888 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe C_drop'45'at_878
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.idV
d_idV_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_898
d_idV_942 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_idV_942 v5
du_idV_942 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_898
du_idV_942 v0
  = let v1 = coe C_id'45'other_916 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe C_id'45'at_906
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.dvPair
d_dvPair_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DropV_870 -> T_IdV_898 -> T_DV_840
d_dvPair_962 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_dvPair_962 v9 v10
du_dvPair_962 :: T_DropV_870 -> T_IdV_898 -> T_DV_840
du_dvPair_962 v0 v1
  = case coe v0 of
      C_drop'45'at_878
        -> case coe v1 of
             C_id'45'at_906 -> coe C_dv'45'at_850
             C_id'45'other_916 -> coe C_dv'45'other_860
             _ -> MAlonzo.RTE.mazUnreachableError
      C_drop'45'other_888 -> coe C_dv'45'other_860
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.dv
d_dv_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_840
d_dv_984 ~v0 ~v1 ~v2 v3 v4 v5 = du_dv_984 v3 v4 v5
du_dv_984 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_840
du_dv_984 v0 v1 v2
  = let v3 = coe C_dv'45'other_860 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              du_dvPair_962 (coe du_dropV_928 (coe v9))
                              (coe du_idV_942 (coe v10))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.HV
d_HV_1000 a0 a1 a2 a3 a4 a5 = ()
data T_HV_1000 = C_hv'45'at_1016 | C_hv'45'other_1026
-- Once.LinCore.CoreOpt.LentPass.CV
d_CV_1036 a0 a1 a2 a3 a4 a5 = ()
data T_CV_1036 = C_cv'45'at_1052 | C_cv'45'other_1062
-- Once.LinCore.CoreOpt.LentPass.cataV
d_cataV_1074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1036
d_cataV_1074 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_cataV_1074 v5
du_cataV_1074 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1036
du_cataV_1074 v0
  = let v1 = coe C_cv'45'other_1062 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v2 v4 v7 v8 v9
           -> case coe v8 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
                  -> coe C_cv'45'at_1052
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.hvLend
d_hvLend_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CV_1036 -> T_HV_1000
d_hvLend_1098 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_hvLend_1098 v7
du_hvLend_1098 :: T_CV_1036 -> T_HV_1000
du_hvLend_1098 v0
  = case coe v0 of
      C_cv'45'at_1052 -> coe C_hv'45'at_1016
      C_cv'45'other_1062 -> coe C_hv'45'other_1026
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.hv
d_hv_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1000
d_hv_1118 ~v0 ~v1 ~v2 v3 v4 v5 = du_hv_1118 v3 v4 v5
du_hv_1118 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1000
du_hv_1118 v0 v1 v2
  = let v3 = coe C_hv'45'other_1026 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> coe du_hvLend_1098 (coe du_cataV_1074 (coe v8))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.KV
d_KV_1132 a0 a1 a2 a3 a4 a5 = ()
data T_KV_1132 = C_kv'45'at_1144 | C_kv'45'other_1154
-- Once.LinCore.CoreOpt.LentPass.RV
d_RV_1164 a0 a1 a2 a3 a4 a5 = ()
data T_RV_1164 = C_rv'45'at_1172 | C_rv'45'other_1182
-- Once.LinCore.CoreOpt.LentPass.BV
d_BV_1192 a0 a1 a2 a3 a4 a5 = ()
data T_BV_1192 = C_bv'45'at_1204 | C_bv'45'other_1214
-- Once.LinCore.CoreOpt.LentPass.rhoV
d_rhoV_1226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1164
d_rhoV_1226 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_rhoV_1226 v4 v5
du_rhoV_1226 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1164
du_rhoV_1226 v0 v1
  = let v2 = coe C_rv'45'other_1182 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v5 v6
                  -> coe C_rv'45'at_1172
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.liftV
d_liftV_1240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1192
d_liftV_1240 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftV_1240 v5
du_liftV_1240 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1192
du_liftV_1240 v0
  = let v1 = coe C_bv'45'other_1214 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5
           -> coe C_bv'45'at_1204
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.kvComp
d_kvComp_1260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RV_1164 -> T_BV_1192 -> T_KV_1132
d_kvComp_1260 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_kvComp_1260 v8 v9
du_kvComp_1260 :: T_RV_1164 -> T_BV_1192 -> T_KV_1132
du_kvComp_1260 v0 v1
  = case coe v0 of
      C_rv'45'at_1172
        -> case coe v1 of
             C_bv'45'at_1204 -> coe C_kv'45'at_1144
             C_bv'45'other_1214 -> coe C_kv'45'other_1154
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rv'45'other_1182 -> coe C_kv'45'other_1154
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.kv
d_kv_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1132
d_kv_1284 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_kv_1284 v4 v5
du_kv_1284 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1132
du_kv_1284 v0 v1
  = let v2 = coe C_kv'45'other_1154 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_kvComp_1260 (coe du_rhoV_1226 (coe v0) (coe v7))
                (coe du_liftV_1240 (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.GV
d_GV_1300 a0 a1 a2 a3 a4 a5 = ()
data T_GV_1300 = C_gv'45'at_1320 | C_gv'45'other_1330
-- Once.LinCore.CoreOpt.LentPass.gvComp
d_gvComp_1346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_HV_1000 -> T_KV_1132 -> T_GV_1300
d_gvComp_1346 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_gvComp_1346 v8 v9
du_gvComp_1346 :: T_HV_1000 -> T_KV_1132 -> T_GV_1300
du_gvComp_1346 v0 v1
  = case coe v0 of
      C_hv'45'at_1016
        -> case coe v1 of
             C_kv'45'at_1144 -> coe C_gv'45'at_1320
             C_kv'45'other_1154 -> coe C_gv'45'other_1330
             _ -> MAlonzo.RTE.mazUnreachableError
      C_hv'45'other_1026 -> coe C_gv'45'other_1330
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.gv
d_gv_1382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1300
d_gv_1382 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_gv_1382 v4 v5
du_gv_1382 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1300
du_gv_1382 v0 v1
  = let v2 = coe C_gv'45'other_1330 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_gvComp_1346 (coe du_hv_1118 (coe v4) (coe v0) (coe v7))
                (coe du_kv_1284 (coe v4) (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.lentVOf
d_lentVOf_1404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DV_840 -> T_GV_1300 -> T_LentV_796
d_lentVOf_1404 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_lentVOf_1404 v8 v9
du_lentVOf_1404 :: T_DV_840 -> T_GV_1300 -> T_LentV_796
du_lentVOf_1404 v0 v1
  = case coe v0 of
      C_dv'45'at_850
        -> case coe v1 of
             C_gv'45'at_1320 -> coe C_lv'45'at_816
             C_gv'45'other_1330 -> coe C_lv'45'other_830
             _ -> MAlonzo.RTE.mazUnreachableError
      C_dv'45'other_860 -> coe C_lv'45'other_830
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentV
d_lentV_1438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_796
d_lentV_1438 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_lentV_1438 v4 v5 v6 v7
du_lentV_1438 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_796
du_lentV_1438 v0 v1 v2 v3
  = coe
      du_lentVOf_1404 (coe du_dv_984 (coe v0) (coe v1) (coe v2))
      (coe du_gv_1382 (coe v0) (coe v3))
-- Once.LinCore.CoreOpt.LentPass.lentComp
d_lentComp_1460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_796 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentComp_1460 v0 v1 ~v2 v3 v4 ~v5 v6 v7 v8 v9
  = du_lentComp_1460 v0 v1 v3 v4 v6 v7 v8 v9
du_lentComp_1460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_796 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lentComp_1460 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_lv'45'at_816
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
                                                              MAlonzo.Code.Once.LinCore.CoreOpt.LentArm.du_lentAt_1052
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
      C_lv'45'other_830
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v3 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentTm
d_lentTm_1486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentTm_1486 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
        -> coe
             du_lentComp_1460 (coe v0) (coe v1) (coe v3) (coe v8) (coe v5)
             (coe
                d_lentTm_1486 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                (coe v11))
             (coe
                d_lentTm_1486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                (coe v12))
             (coe
                du_lentV_1438 (coe v8) (coe v4)
                (coe
                   d_lentTm_1486 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                   (coe v11))
                (coe
                   d_lentTm_1486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                   (coe v12)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_lentTm_1486
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v5) (coe v12))
                           (d_lentTm_1486
                              (coe v0) (coe v1) (coe v2) (coe v15) (coe v17) (coe v5) (coe v13))
                    _ -> coe v6
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_lentTm_1486
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1486
                       (coe v0) (coe v1) (coe v2) (coe v14) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13 v14
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13
             (d_lentTm_1486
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
                           (d_lentTm_1486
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
             (d_lentTm_1486
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v5) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_lentTm_1486
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_lentTm_1486
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v11 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_lentTm_1486
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1486
                       (coe v0) (coe v1) (coe v14) (coe v3) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_lentTm_1486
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
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lam'8242'_1254
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1486 (coe v0) (coe v1)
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
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'8242'_1142
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1486 (coe v0) (coe v1) (coe v3) (coe v16) (coe v17)
                       (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'7580''8242'_1198
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1486 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_iter'8242'_1302
             (coe v2) (coe v3) (coe v4) (coe v10) (coe v11)
             (coe
                d_lentTm_1486 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v5) (coe v10))
      _ -> coe v6
-- Once.LinCore.CoreOpt.LentPass.lentBody
d_lentBody_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2494 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2494
d_lentBody_1574 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v5 v6 v7 v8 v9
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2508 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_body1P_1568 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1486 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v3) (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_882
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v6)
                       (coe
                          d_lentTm_1486 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                             (coe v8))
                          (coe v9) (coe v3) (coe v14)))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2520 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_bodyωP_1598 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1486 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                       (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_882 (coe v7)
                       (coe v8) (coe v9) (coe v6)
                       (coe
                          d_lentTm_1486 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                          (coe v14)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentDefs
d_lentDefs_1594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522
d_lentDefs_1594 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2524 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2530 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2530
                    (d_lentDefs_1594 (coe v0) (coe v7) (coe v5))
                    (d_lentBody_1574
                       (coe v0) (coe v7) (coe v8)
                       (coe d_lentDefs_1594 (coe v0) (coe v7) (coe v5)) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
