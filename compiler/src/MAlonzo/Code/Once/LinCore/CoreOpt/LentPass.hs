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
d_lentOn_298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Bool
d_lentOn_298 ~v0 = du_lentOn_298
du_lentOn_298 :: Bool
du_lentOn_298
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lentOn_770
-- Once.LinCore.CoreOpt.LentPass._.LAlg
d_LAlg_784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LAlg_784 = erased
-- Once.LinCore.CoreOpt.LentPass.LentV
d_LentV_798 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_LentV_798 = C_lv'45'at_818 | C_lv'45'other_832
-- Once.LinCore.CoreOpt.LentPass.DV
d_DV_842 a0 a1 a2 a3 a4 a5 = ()
data T_DV_842 = C_dv'45'at_852 | C_dv'45'other_862
-- Once.LinCore.CoreOpt.LentPass.DropV
d_DropV_872 a0 a1 a2 a3 a4 a5 = ()
data T_DropV_872 = C_drop'45'at_880 | C_drop'45'other_890
-- Once.LinCore.CoreOpt.LentPass.IdV
d_IdV_900 a0 a1 a2 a3 a4 a5 = ()
data T_IdV_900 = C_id'45'at_908 | C_id'45'other_918
-- Once.LinCore.CoreOpt.LentPass.dropV
d_dropV_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_872
d_dropV_930 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_dropV_930 v5
du_dropV_930 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DropV_872
du_dropV_930 v0
  = let v1 = coe C_drop'45'other_890 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe C_drop'45'at_880
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.idV
d_idV_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_900
d_idV_944 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_idV_944 v5
du_idV_944 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_IdV_900
du_idV_944 v0
  = let v1 = coe C_id'45'other_918 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe C_id'45'at_908
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.dvPair
d_dvPair_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DropV_872 -> T_IdV_900 -> T_DV_842
d_dvPair_964 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_dvPair_964 v9 v10
du_dvPair_964 :: T_DropV_872 -> T_IdV_900 -> T_DV_842
du_dvPair_964 v0 v1
  = case coe v0 of
      C_drop'45'at_880
        -> case coe v1 of
             C_id'45'at_908 -> coe C_dv'45'at_852
             C_id'45'other_918 -> coe C_dv'45'other_862
             _ -> MAlonzo.RTE.mazUnreachableError
      C_drop'45'other_890 -> coe C_dv'45'other_862
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.dv
d_dv_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_842
d_dv_986 ~v0 ~v1 ~v2 v3 v4 v5 = du_dv_986 v3 v4 v5
du_dv_986 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_DV_842
du_dv_986 v0 v1 v2
  = let v3 = coe C_dv'45'other_862 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              du_dvPair_964 (coe du_dropV_930 (coe v9))
                              (coe du_idV_944 (coe v10))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.HV
d_HV_1002 a0 a1 a2 a3 a4 a5 = ()
data T_HV_1002 = C_hv'45'at_1018 | C_hv'45'other_1028
-- Once.LinCore.CoreOpt.LentPass.CV
d_CV_1038 a0 a1 a2 a3 a4 a5 = ()
data T_CV_1038 = C_cv'45'at_1054 | C_cv'45'other_1064
-- Once.LinCore.CoreOpt.LentPass.cataV
d_cataV_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1038
d_cataV_1076 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_cataV_1076 v5
du_cataV_1076 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_CV_1038
du_cataV_1076 v0
  = let v1 = coe C_cv'45'other_1064 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v2 v4 v7 v8 v9
           -> case coe v8 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
                  -> coe C_cv'45'at_1054
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.hvLend
d_hvLend_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_CV_1038 -> T_HV_1002
d_hvLend_1100 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_hvLend_1100 v7
du_hvLend_1100 :: T_CV_1038 -> T_HV_1002
du_hvLend_1100 v0
  = case coe v0 of
      C_cv'45'at_1054 -> coe C_hv'45'at_1018
      C_cv'45'other_1064 -> coe C_hv'45'other_1028
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.hv
d_hv_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1002
d_hv_1120 ~v0 ~v1 ~v2 v3 v4 v5 = du_hv_1120 v3 v4 v5
du_hv_1120 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_HV_1002
du_hv_1120 v0 v1 v2
  = let v3 = coe C_hv'45'other_1028 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> coe du_hvLend_1100 (coe du_cataV_1076 (coe v8))
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.LentPass.KV
d_KV_1134 a0 a1 a2 a3 a4 a5 = ()
data T_KV_1134 = C_kv'45'at_1146 | C_kv'45'other_1156
-- Once.LinCore.CoreOpt.LentPass.RV
d_RV_1166 a0 a1 a2 a3 a4 a5 = ()
data T_RV_1166 = C_rv'45'at_1174 | C_rv'45'other_1184
-- Once.LinCore.CoreOpt.LentPass.BV
d_BV_1194 a0 a1 a2 a3 a4 a5 = ()
data T_BV_1194 = C_bv'45'at_1206 | C_bv'45'other_1216
-- Once.LinCore.CoreOpt.LentPass.rhoV
d_rhoV_1228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1166
d_rhoV_1228 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_rhoV_1228 v4 v5
du_rhoV_1228 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RV_1166
du_rhoV_1228 v0 v1
  = let v2 = coe C_rv'45'other_1184 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v5 v6
                  -> coe C_rv'45'at_1174
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.liftV
d_liftV_1242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1194
d_liftV_1242 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_liftV_1242 v5
du_liftV_1242 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_BV_1194
du_liftV_1242 v0
  = let v1 = coe C_bv'45'other_1216 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v5
           -> coe C_bv'45'at_1206
         _ -> coe v1)
-- Once.LinCore.CoreOpt.LentPass.kvComp
d_kvComp_1262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RV_1166 -> T_BV_1194 -> T_KV_1134
d_kvComp_1262 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_kvComp_1262 v8 v9
du_kvComp_1262 :: T_RV_1166 -> T_BV_1194 -> T_KV_1134
du_kvComp_1262 v0 v1
  = case coe v0 of
      C_rv'45'at_1174
        -> case coe v1 of
             C_bv'45'at_1206 -> coe C_kv'45'at_1146
             C_bv'45'other_1216 -> coe C_kv'45'other_1156
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rv'45'other_1184 -> coe C_kv'45'other_1156
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.kv
d_kv_1286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1134
d_kv_1286 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_kv_1286 v4 v5
du_kv_1286 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_KV_1134
du_kv_1286 v0 v1
  = let v2 = coe C_kv'45'other_1156 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_kvComp_1262 (coe du_rhoV_1228 (coe v0) (coe v7))
                (coe du_liftV_1242 (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.GV
d_GV_1302 a0 a1 a2 a3 a4 a5 = ()
data T_GV_1302 = C_gv'45'at_1322 | C_gv'45'other_1332
-- Once.LinCore.CoreOpt.LentPass.gvComp
d_gvComp_1348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_HV_1002 -> T_KV_1134 -> T_GV_1302
d_gvComp_1348 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_gvComp_1348 v8 v9
du_gvComp_1348 :: T_HV_1002 -> T_KV_1134 -> T_GV_1302
du_gvComp_1348 v0 v1
  = case coe v0 of
      C_hv'45'at_1018
        -> case coe v1 of
             C_kv'45'at_1146 -> coe C_gv'45'at_1322
             C_kv'45'other_1156 -> coe C_gv'45'other_1332
             _ -> MAlonzo.RTE.mazUnreachableError
      C_hv'45'other_1028 -> coe C_gv'45'other_1332
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.gv
d_gv_1384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1302
d_gv_1384 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_gv_1384 v4 v5
du_gv_1384 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_GV_1302
du_gv_1384 v0 v1
  = let v2 = coe C_gv'45'other_1332 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe
                du_gvComp_1348 (coe du_hv_1120 (coe v4) (coe v0) (coe v7))
                (coe du_kv_1286 (coe v4) (coe v8))
         _ -> coe v2)
-- Once.LinCore.CoreOpt.LentPass.lentVOf
d_lentVOf_1406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_DV_842 -> T_GV_1302 -> T_LentV_798
d_lentVOf_1406 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_lentVOf_1406 v8 v9
du_lentVOf_1406 :: T_DV_842 -> T_GV_1302 -> T_LentV_798
du_lentVOf_1406 v0 v1
  = case coe v0 of
      C_dv'45'at_852
        -> case coe v1 of
             C_gv'45'at_1322 -> coe C_lv'45'at_818
             C_gv'45'other_1332 -> coe C_lv'45'other_832
             _ -> MAlonzo.RTE.mazUnreachableError
      C_dv'45'other_862 -> coe C_lv'45'other_832
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentV
d_lentV_1440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_798
d_lentV_1440 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_lentV_1440 v4 v5 v6 v7
du_lentV_1440 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentV_798
du_lentV_1440 v0 v1 v2 v3
  = coe
      du_lentVOf_1406 (coe du_dv_986 (coe v0) (coe v1) (coe v2))
      (coe du_gv_1384 (coe v0) (coe v3))
-- Once.LinCore.CoreOpt.LentPass.lentComp
d_lentComp_1462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_798 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentComp_1462 v0 v1 ~v2 v3 v4 ~v5 v6 v7 v8 v9
  = du_lentComp_1462 v0 v1 v3 v4 v6 v7 v8 v9
du_lentComp_1462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_LentV_798 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lentComp_1462 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      C_lv'45'at_818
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
      C_lv'45'other_832
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v3 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentTm
d_lentTm_1488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lentTm_1488 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
        -> coe
             du_lentComp_1462 (coe v0) (coe v1) (coe v3) (coe v8) (coe v5)
             (coe
                d_lentTm_1488 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                (coe v11))
             (coe
                d_lentTm_1488 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                (coe v12))
             (coe
                du_lentV_1440 (coe v8) (coe v4)
                (coe
                   d_lentTm_1488 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                   (coe v11))
                (coe
                   d_lentTm_1488 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                   (coe v12)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_lentTm_1488
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v5) (coe v12))
                           (d_lentTm_1488
                              (coe v0) (coe v1) (coe v2) (coe v15) (coe v17) (coe v5) (coe v13))
                    _ -> coe v6
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_lentTm_1488
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1488
                       (coe v0) (coe v1) (coe v2) (coe v14) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13 v14
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13
             (d_lentTm_1488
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
                           (d_lentTm_1488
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
             (d_lentTm_1488
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v5) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_lentTm_1488
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_lentTm_1488
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v11 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_lentTm_1488
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5) (coe v11))
                    (d_lentTm_1488
                       (coe v0) (coe v1) (coe v14) (coe v3) (coe v4) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_lentTm_1488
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
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lam'8242'_1220
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1488 (coe v0) (coe v1)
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
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'8242'_1108
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1488 (coe v0) (coe v1) (coe v3) (coe v16) (coe v17)
                       (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_lamω'7580''8242'_1164
                    (coe v15) (coe v3) (coe v16) (coe v17) (coe v12) (coe v13)
                    (coe
                       d_lentTm_1488 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v5) (coe v12))
             _ -> coe v6
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_iter'8242'_1268
             (coe v2) (coe v3) (coe v4) (coe v10) (coe v11)
             (coe
                d_lentTm_1488 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v5) (coe v10))
      _ -> coe v6
-- Once.LinCore.CoreOpt.LentPass.lentBody
d_lentBody_1576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528
d_lentBody_1576 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v5 v6 v7 v8 v9
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2542 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_body1P_1394 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1488 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v3) (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_884
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                          (coe v8))
                       (coe v9) (coe v6)
                       (coe
                          d_lentTm_1488 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                             (coe v8))
                          (coe v9) (coe v3) (coe v14)))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2554 v14 v15
               -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.du_bodyωP_1424 (coe v14)
                    (coe v15)
                    (coe
                       d_lentTm_1488 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                       (coe v14))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_884 (coe v7)
                       (coe v8) (coe v9) (coe v6)
                       (coe
                          d_lentTm_1488 (coe v0) (coe v1) (coe v7) (coe v8) (coe v9) (coe v3)
                          (coe v14)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.LentPass.lentDefs
d_lentDefs_1596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556
d_lentDefs_1596 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2558 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2564 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2564
                    (d_lentDefs_1596 (coe v0) (coe v7) (coe v5))
                    (d_lentBody_1576
                       (coe v0) (coe v7) (coe v8)
                       (coe d_lentDefs_1596 (coe v0) (coe v7) (coe v5)) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
