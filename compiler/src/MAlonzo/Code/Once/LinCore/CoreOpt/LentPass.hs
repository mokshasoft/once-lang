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

-- Once.LinCore.CoreOpt.LentPass._.Blk
d_Blk_32 a0 a1 a2 a3 a4 a5 = ()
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
-- Once.LinCore.CoreOpt.LentPass._.WalkV
d_WalkV_776 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.CoreOpt.LentPass._.LAlg
d_LAlg_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LAlg_820 = erased
-- Once.LinCore.CoreOpt.LentPass.LentV
d_LentV_834 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_LentV_834 = C_lv'45'at_854 | C_lv'45'other_868
-- Once.LinCore.CoreOpt.LentPass.DV
d_DV_878 a0 a1 a2 a3 a4 a5 = ()
data T_DV_878 = C_dv'45'at_888 | C_dv'45'other_898
-- Once.LinCore.CoreOpt.LentPass.DropV
d_DropV_908 a0 a1 a2 a3 a4 a5 = ()
data T_DropV_908 = C_drop'45'at_916 | C_drop'45'other_926
-- Once.LinCore.CoreOpt.LentPass.IdV
d_IdV_936 a0 a1 a2 a3 a4 a5 = ()
data T_IdV_936 = C_id'45'at_944 | C_id'45'other_954
-- Once.LinCore.CoreOpt.LentPass.dropV
d_dropV_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_908
d_dropV_966 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_dropV_966 v5
du_dropV_966 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_908
du_dropV_966 v0
  = let v1 = coe C_drop'45'other_926 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe C_drop'45'at_916
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.idV
d_idV_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_936
d_idV_980 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_idV_980 v5
du_idV_980 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_936
du_idV_980 v0
  = let v1 = coe C_id'45'other_954 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe C_id'45'at_944
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.dvPair
d_dvPair_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DropV_908 -> T_IdV_936 -> T_DV_878
d_dvPair_1000 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_dvPair_1000 v9 v10
du_dvPair_1000 :: T_DropV_908 -> T_IdV_936 -> T_DV_878
du_dvPair_1000 v0 v1
  = case coe v0 of
      C_drop'45'at_916
        -> case coe v1 of
             C_id'45'at_944 -> coe C_dv'45'at_888
             C_id'45'other_954 -> coe C_dv'45'other_898
             _ -> MAlonzo.RTE.mazUnreachableError
      C_drop'45'other_926 -> coe C_dv'45'other_898
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.dv
d_dv_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_878
d_dv_1022 ~v0 ~v1 ~v2 v3 v4 v5 = du_dv_1022 v3 v4 v5
du_dv_1022 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_878
du_dv_1022 v0 v1 v2
  = let v3 = coe C_dv'45'other_898 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              du_dvPair_1000 (coe du_dropV_966 (coe v9))
                              (coe du_idV_980 (coe v10))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.HV
d_HV_1038 a0 a1 a2 a3 a4 a5 = ()
data T_HV_1038 = C_hv'45'at_1054 | C_hv'45'other_1064
-- Once.LinCore.CoreOpt.LentPass.CV
d_CV_1074 a0 a1 a2 a3 a4 a5 = ()
data T_CV_1074 = C_cv'45'at_1090 | C_cv'45'other_1100
-- Once.LinCore.CoreOpt.LentPass.cataV
d_cataV_1112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1074
d_cataV_1112 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_cataV_1112 v5
du_cataV_1112 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1074
du_cataV_1112 v0
  = let v1 = coe C_cv'45'other_1100 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v2 v4 v7 v8 v9
           -> case coe v8 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
                  -> coe C_cv'45'at_1090
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.hvLend
d_hvLend_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CV_1074 -> T_HV_1038
d_hvLend_1136 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_hvLend_1136 v7
du_hvLend_1136 :: T_CV_1074 -> T_HV_1038
du_hvLend_1136 v0
  = case coe v0 of
      C_cv'45'at_1090 -> coe C_hv'45'at_1054
      C_cv'45'other_1100 -> coe C_hv'45'other_1064
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.hv
d_hv_1156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1038
d_hv_1156 ~v0 ~v1 ~v2 v3 v4 v5 = du_hv_1156 v3 v4 v5
du_hv_1156 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1038
du_hv_1156 v0 v1 v2
  = let v3 = coe C_hv'45'other_1064 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> coe du_hvLend_1136 (coe du_cataV_1112 (coe v8))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.KV
d_KV_1170 a0 a1 a2 a3 a4 a5 = ()
data T_KV_1170 = C_kv'45'at_1182 | C_kv'45'other_1192
-- Once.LinCore.CoreOpt.LentPass.RV
d_RV_1202 a0 a1 a2 a3 a4 a5 = ()
data T_RV_1202 = C_rv'45'at_1210 | C_rv'45'other_1220
-- Once.LinCore.CoreOpt.LentPass.BV
d_BV_1230 a0 a1 a2 a3 a4 a5 = ()
data T_BV_1230 = C_bv'45'at_1242 | C_bv'45'other_1252
-- Once.LinCore.CoreOpt.LentPass.rhoV
d_rhoV_1264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1202
d_rhoV_1264 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_rhoV_1264 v4 v5
du_rhoV_1264 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1202
du_rhoV_1264 v0 v1
  = let v2 = coe C_rv'45'other_1220 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v5 v6
                  -> coe C_rv'45'at_1210
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.liftV
d_liftV_1278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1230
d_liftV_1278 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftV_1278 v5
du_liftV_1278 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1230
du_liftV_1278 v0
  = let v1 = coe C_bv'45'other_1252 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5
           -> coe C_bv'45'at_1242
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.kvComp
d_kvComp_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RV_1202 -> T_BV_1230 -> T_KV_1170
d_kvComp_1298 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_kvComp_1298 v8 v9
du_kvComp_1298 :: T_RV_1202 -> T_BV_1230 -> T_KV_1170
du_kvComp_1298 v0 v1
  = case coe v0 of
      C_rv'45'at_1210
        -> case coe v1 of
             C_bv'45'at_1242 -> coe C_kv'45'at_1182
             C_bv'45'other_1252 -> coe C_kv'45'other_1192
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rv'45'other_1220 -> coe C_kv'45'other_1192
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.kv
d_kv_1322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1170
d_kv_1322 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_kv_1322 v4 v5
du_kv_1322 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1170
du_kv_1322 v0 v1
  = let v2 = coe C_kv'45'other_1192 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_kvComp_1298 (coe du_rhoV_1264 (coe v0) (coe v7))
                (coe du_liftV_1278 (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.GV
d_GV_1338 a0 a1 a2 a3 a4 a5 = ()
data T_GV_1338 = C_gv'45'at_1358 | C_gv'45'other_1368
-- Once.LinCore.CoreOpt.LentPass.gvComp
d_gvComp_1384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_HV_1038 -> T_KV_1170 -> T_GV_1338
d_gvComp_1384 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_gvComp_1384 v8 v9
du_gvComp_1384 :: T_HV_1038 -> T_KV_1170 -> T_GV_1338
du_gvComp_1384 v0 v1
  = case coe v0 of
      C_hv'45'at_1054
        -> case coe v1 of
             C_kv'45'at_1182 -> coe C_gv'45'at_1358
             C_kv'45'other_1192 -> coe C_gv'45'other_1368
             _ -> MAlonzo.RTE.mazUnreachableError
      C_hv'45'other_1064 -> coe C_gv'45'other_1368
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.gv
d_gv_1420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1338
d_gv_1420 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_gv_1420 v4 v5
du_gv_1420 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1338
du_gv_1420 v0 v1
  = let v2 = coe C_gv'45'other_1368 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_gvComp_1384 (coe du_hv_1156 (coe v4) (coe v0) (coe v7))
                (coe du_kv_1322 (coe v4) (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.lentVOf
d_lentVOf_1442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DV_878 -> T_GV_1338 -> T_LentV_834
d_lentVOf_1442 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_lentVOf_1442 v8 v9
du_lentVOf_1442 :: T_DV_878 -> T_GV_1338 -> T_LentV_834
du_lentVOf_1442 v0 v1
  = case coe v0 of
      C_dv'45'at_888
        -> case coe v1 of
             C_gv'45'at_1358 -> coe C_lv'45'at_854
             C_gv'45'other_1368 -> coe C_lv'45'other_868
             _ -> MAlonzo.RTE.mazUnreachableError
      C_dv'45'other_898 -> coe C_lv'45'other_868
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentV
d_lentV_1476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_834
d_lentV_1476 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_lentV_1476 v4 v5 v6 v7
du_lentV_1476 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_834
du_lentV_1476 v0 v1 v2 v3
  = coe
      du_lentVOf_1442 (coe du_dv_1022 (coe v0) (coe v1) (coe v2))
      (coe du_gv_1420 (coe v0) (coe v3))
-- Once.LinCore.CoreOpt.LentPass.lentComp
d_lentComp_1498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_834 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentComp_1498 v0 v1 ~v2 v3 v4 ~v5 v6 v7 v8 v9
  = du_lentComp_1498 v0 v1 v3 v4 v6 v7 v8 v9
du_lentComp_1498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_834 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lentComp_1498 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_lv'45'at_854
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
      C_lv'45'other_868
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v3 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentTm
d_lentTm_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentTm_1524 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
        -> coe
             du_lentComp_1498 (coe v0) (coe v1) (coe v3) (coe v8) (coe v5)
             (coe
                d_lentTm_1524 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                (coe v11))
             (coe
                d_lentTm_1524 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                (coe v12))
             (coe
                du_lentV_1476 (coe v8) (coe v4)
                (coe
                   d_lentTm_1524 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                   (coe v11))
                (coe
                   d_lentTm_1524 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                   (coe v12)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_lentTm_1524
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v5) (coe v12))
                           (d_lentTm_1524
                              (coe v0) (coe v1) (coe v2) (coe v15) (coe v17) (coe v5) (coe v13))
                    _ -> coe v6
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_lentTm_1524
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1524
                       (coe v0) (coe v1) (coe v2) (coe v14) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13 v14
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13
             (d_lentTm_1524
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
                           (d_lentTm_1524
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
             (d_lentTm_1524
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v5) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_lentTm_1524
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_lentTm_1524
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v11 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_lentTm_1524
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1524
                       (coe v0) (coe v1) (coe v14) (coe v3) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_lentTm_1524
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
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lam'8242'_1292
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1524 (coe v0) (coe v1)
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
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'8242'_1180
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1524 (coe v0) (coe v1) (coe v3) (coe v16) (coe v17)
                       (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'7580''8242'_1236
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1524 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v10 v11
        -> coe
             d_lentIt_1538 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v10) (coe v11)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_walkV_874 (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v10) (coe v11))
      _ -> coe v6
-- Once.LinCore.CoreOpt.LentPass.lentIt
d_lentIt_1538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentIt_1538 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'L_836
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v17 v20 v21
               -> case coe v17 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v22 v23
                      -> case coe v22 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v24 v25
                             -> case coe v23 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v26 v27
                                    -> case coe v27 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v28 v29
                                           -> case coe v28 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v30
                                                  -> case coe v20 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v35 v36
                                                         -> case coe v35 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v38 v41 v42
                                                                -> case coe v42 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v44 v47 v48
                                                                       -> case coe v36 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v50 v53 v54
                                                                              -> case coe v54 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v56 v59 v60
                                                                                     -> case coe
                                                                                               v59 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v66 v67
                                                                                            -> case coe
                                                                                                      v67 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v69 v72 v73
                                                                                                   -> case coe
                                                                                                             v7 of
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v80 v81
                                                                                                          -> coe
                                                                                                               MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_keepL_1082
                                                                                                               (coe
                                                                                                                  v30)
                                                                                                               (coe
                                                                                                                  v24)
                                                                                                               (coe
                                                                                                                  v4)
                                                                                                               (coe
                                                                                                                  v47)
                                                                                                               (coe
                                                                                                                  v72)
                                                                                                               (coe
                                                                                                                  v80)
                                                                                                               (coe
                                                                                                                  v81)
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_reroundL_1040
                                                                                                                  (coe
                                                                                                                     v2)
                                                                                                                  (coe
                                                                                                                     v30)
                                                                                                                  (coe
                                                                                                                     v24)
                                                                                                                  (coe
                                                                                                                     v4)
                                                                                                                  (coe
                                                                                                                     d_lentTm_1524
                                                                                                                     (coe
                                                                                                                        v0)
                                                                                                                     (coe
                                                                                                                        v1)
                                                                                                                     (coe
                                                                                                                        v2)
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                        (coe
                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                        (coe
                                                                                                                           v24))
                                                                                                                     (coe
                                                                                                                        v4)
                                                                                                                     (coe
                                                                                                                        v5)
                                                                                                                     (coe
                                                                                                                        v47))
                                                                                                                  (coe
                                                                                                                     d_lentTm_1524
                                                                                                                     (coe
                                                                                                                        v0)
                                                                                                                     (coe
                                                                                                                        v1)
                                                                                                                     (coe
                                                                                                                        v2)
                                                                                                                     (coe
                                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                        (coe
                                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                           (coe
                                                                                                                              v28)
                                                                                                                           (coe
                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                        (coe
                                                                                                                           v24))
                                                                                                                     (coe
                                                                                                                        v24)
                                                                                                                     (coe
                                                                                                                        v5)
                                                                                                                     (coe
                                                                                                                        v72)))
                                                                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'N_850
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v16 v19 v20
               -> case coe v16 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v21 v22
                      -> case coe v21 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v23 v24
                             -> case coe v19 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v29 v30
                                    -> case coe v29 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v32 v35 v36
                                           -> case coe v36 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v38 v41 v42
                                                  -> case coe v30 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v44 v47 v48
                                                         -> case coe v48 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v50 v53 v54
                                                                -> case coe v53 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v60 v61
                                                                       -> case coe v61 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v63 v66 v67
                                                                              -> case coe v7 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v73 v74
                                                                                     -> coe
                                                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_keepN_1110
                                                                                          (coe v23)
                                                                                          (coe v4)
                                                                                          (coe v41)
                                                                                          (coe v66)
                                                                                          (coe v73)
                                                                                          (coe v74)
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_reroundN_1058
                                                                                             (coe
                                                                                                v2)
                                                                                             (coe
                                                                                                v23)
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                d_lentTm_1524
                                                                                                (coe
                                                                                                   v0)
                                                                                                (coe
                                                                                                   v1)
                                                                                                (coe
                                                                                                   v2)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                   (coe
                                                                                                      v23))
                                                                                                (coe
                                                                                                   v4)
                                                                                                (coe
                                                                                                   v5)
                                                                                                (coe
                                                                                                   v41))
                                                                                             (coe
                                                                                                d_lentTm_1524
                                                                                                (coe
                                                                                                   v0)
                                                                                                (coe
                                                                                                   v1)
                                                                                                (coe
                                                                                                   v2)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                   (coe
                                                                                                      v23))
                                                                                                (coe
                                                                                                   v23)
                                                                                                (coe
                                                                                                   v5)
                                                                                                (coe
                                                                                                   v66)))
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'no_860
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_iter'8242'_1340
             (coe v2) (coe v3) (coe v4) (coe v6) (coe v7)
             (coe
                d_lentTm_1524 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentBody
d_lentBody_1652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
d_lentBody_1652 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v5 v6 v7 v8 v9
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_body1P_1640 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1524 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v3) (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v6)
                       (coe
                          d_lentTm_1524 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                             (coe v8))
                          (coe v9) (coe v3) (coe v14)))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_bodyωP_1670 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1524 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                       (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134 (coe v7)
                       (coe v8) (coe v9) (coe v6)
                       (coe
                          d_lentTm_1524 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                          (coe v14)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentDefs
d_lentDefs_1672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
d_lentDefs_1672 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578
                    (d_lentDefs_1672 (coe v0) (coe v7) (coe v5))
                    (d_lentBody_1652
                       (coe v0) (coe v7) (coe v8)
                       (coe d_lentDefs_1672 (coe v0) (coe v7) (coe v5)) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
