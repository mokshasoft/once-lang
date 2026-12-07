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

module MAlonzo.Code.Once.LinCore.CoreOpt where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt._.Blk
d_Blk_30 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt._.Body
d_Body_32 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt._.Cx
d_Cx_40 a0 = ()
-- Once.LinCore.CoreOpt._.Defs
d_Defs_42 a0 a1 = ()
-- Once.LinCore.CoreOpt._.Gd
d_Gd_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 -> ()
d_Gd_50 = erased
-- Once.LinCore.CoreOpt._.Gr
d_Gr_52 a0 = ()
-- Once.LinCore.CoreOpt._.Hold
d_Hold_54 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt._.Kd
d_Kd_60 a0 = ()
-- Once.LinCore.CoreOpt._.LF
d_LF_68 a0 = ()
-- Once.LinCore.CoreOpt._.LF∙
d_LF'8729'_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_LF'8729'_70 ~v0 = du_LF'8729'_70
du_LF'8729'_70 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
du_LF'8729'_70 = coe MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
-- Once.LinCore.CoreOpt._.LTm
d_LTm_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> ()
d_LTm_72 = erased
-- Once.LinCore.CoreOpt._.LTy
d_LTy_74 a0 = ()
-- Once.LinCore.CoreOpt._.Sig
d_Sig_100 a0 = ()
-- Once.LinCore.CoreOpt._.Tm
d_Tm_104 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt._.Sig.info
d_info_672 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_672 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)
-- Once.LinCore.CoreOpt._.Sig.sA
d_sA_674 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_674 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v0)
-- Once.LinCore.CoreOpt._.Sig.sB
d_sB_676 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_676 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v0)
-- Once.LinCore.CoreOpt.m2
d_m2_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_m2_768 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_m2_768 v4 v5 v6
du_m2_768 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_m2_768 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v3 v4)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.m1
d_m1_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> () -> (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> Maybe AgdaAny
d_m1_786 ~v0 ~v1 ~v2 v3 v4 = du_m1_786 v3 v4
du_m1_786 :: (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> Maybe AgdaAny
du_m1_786 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.blk?
d_blk'63'_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Blk_826
d_blk'63'_804 ~v0 ~v1 v2 v3 v4 v5 = du_blk'63'_804 v2 v3 v4 v5
du_blk'63'_804 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Blk_826
du_blk'63'_804 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.C_lid_844
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'id_1216)
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v5 v8 v9
        -> coe
             du_m2_768 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45''8728'_1230)
             (coe du_blk'63'_804 (coe v0) (coe v5) (coe v2) (coe v8))
             (coe du_blk'63'_804 (coe v0) (coe v1) (coe v5) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
                      -> coe
                           du_m2_768 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45''8855'_1246)
                           (coe du_blk'63'_804 (coe v0) (coe v11) (coe v13) (coe v9))
                           (coe du_blk'63'_804 (coe v0) (coe v12) (coe v14) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_ρl_872
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'ρ_1252)
      MAlonzo.Code.Once.LinCore.Core.C_ρl'8315'_878
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'ρ'8315'_1258)
      MAlonzo.Code.Once.LinCore.Core.C_lul_884
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul_1264)
      MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_890
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lul'8315'_1270)
      MAlonzo.Code.Once.LinCore.Core.C_lassoc_900
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'assoc_1280)
      MAlonzo.Code.Once.LinCore.Core.C_lassoc'8315'_910
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'assoc'8315'_1290)
      MAlonzo.Code.Once.LinCore.Core.C_lswap_918
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'swap_1298)
      MAlonzo.Code.Once.LinCore.Core.C_dup_924
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'dup_1304)
      MAlonzo.Code.Once.LinCore.Core.C_drop_930
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'drop_1310)
      MAlonzo.Code.Once.LinCore.Core.C_linl_938
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inl_1318)
      MAlonzo.Code.Once.LinCore.Core.C_linr_946
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'inr_1326)
      MAlonzo.Code.Once.LinCore.Core.C_lcase_956 v8 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v10 v11
               -> coe
                    du_m2_768 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'case_1340)
                    (coe du_blk'63'_804 (coe v0) (coe v10) (coe v2) (coe v8))
                    (coe du_blk'63'_804 (coe v0) (coe v11) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lzero_962
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'zero_1346)
      MAlonzo.Code.Once.LinCore.Core.C_ldist_972
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'dist_1356)
      MAlonzo.Code.Once.LinCore.Core.C_lIn_978
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'in_1362)
      MAlonzo.Code.Once.LinCore.Core.C_lOutμ_984
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'out_1368)
      MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v4 v6 v9 v10
        -> coe
             du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'cata_1384)
             (coe
                du_blk'63'_804
                (coe
                   MAlonzo.Code.Once.LinCore.Core.du_algE_792 (coe v4) (coe v6)
                   (coe v9))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                   (coe MAlonzo.Code.Once.LinCore.Core.du_algF_808 (coe v4) (coe v9))
                   (coe v2))
                (coe v2) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.C_lclo_1016 v4 v5 v6 v7 v8 v9 v10 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'clo_1404)
      MAlonzo.Code.Once.LinCore.Core.C_lapp_1030 v5 v10
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.C_act_158
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'app_1418)
             MAlonzo.Code.Once.LinCore.Core.C_eff_160
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lend_1040 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
                      -> coe
                           du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lend_1430)
                           (coe
                              du_blk'63'_804
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0) (coe v9))
                              (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v7
        -> coe
             du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lift_1440)
             (coe
                du_blk'63'_804 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                (coe v1) (coe v2) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.C_bfst_1058 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
               -> coe
                    du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'fst_1452)
                    (coe du_blk'63'_804 (coe v9) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
               -> coe
                    du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'snd_1464)
                    (coe du_blk'63'_804 (coe v10) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v10 v11
               -> coe
                    du_m2_768 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'caseE_1478)
                    (coe du_blk'63'_804 (coe v10) (coe v1) (coe v2) (coe v8))
                    (coe du_blk'63'_804 (coe v11) (coe v1) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bout_1086 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C_μt_194 v8
               -> coe
                    du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'bout_1488)
                    (coe
                       du_blk'63'_804
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v8) (coe v0))
                       (coe v1) (coe v2) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bcopy_1090
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'copy_1492)
      MAlonzo.Code.Once.LinCore.Core.C_bapp_1102 v5 v9
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.C_act_158
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'bapp_1504)
             MAlonzo.Code.Once.LinCore.Core.C_eff_160
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lam_1520)
      MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lamω_1536)
      MAlonzo.Code.Once.LinCore.Core.C_lev_1140
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v8 v9
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v10 v11 v12 v13
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.C_act_158
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'ev_1544)
                           MAlonzo.Code.Once.LinCore.Core.C_eff_160
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bev_1148
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v7 v8 v9 v10
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.C_act_158
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'bev_1550)
                    MAlonzo.Code.Once.LinCore.Core.C_eff_160
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'lamω'7580'_1566)
      MAlonzo.Code.Once.LinCore.Core.C_levω_1172
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v8 v9
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v10 v11 v12 v13
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.C_act_158
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'evω_1574)
                           MAlonzo.Code.Once.LinCore.Core.C_eff_160
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lunf_1180
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'unf_1582)
      MAlonzo.Code.Once.LinCore.Core.C_lout_1186
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'nout_1588)
      MAlonzo.Code.Once.LinCore.Core.C_lconst_1192 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'const_1596)
      MAlonzo.Code.Once.LinCore.Core.C_lop_1198 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_k'45'op_1602)
      MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v7 v8
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.gd?
d_gd'63'_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 -> Maybe AgdaAny
d_gd'63'_882 ~v0 ~v1 v2 v3 v4 v5 v6 = du_gd'63'_882 v2 v3 v4 v5 v6
du_gd'63'_882 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 -> Maybe AgdaAny
du_gd'63'_882 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.C_act_158
        -> coe du_blk'63'_804 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Once.LinCore.Core.C_eff_160
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.wordsOnly
d_wordsOnly_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> Bool
d_wordsOnly_892 ~v0 v1 = du_wordsOnly_892 v1
du_wordsOnly_892 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> Bool
du_wordsOnly_892 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_One_180
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.C_Zero_182
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_wordsOnly_892 (coe v1)) (coe du_wordsOnly_892 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_wordsOnly_892 (coe v1)) (coe du_wordsOnly_892 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.C_Ct_188 v1 v2
        -> coe du_wordsOnly_892 (coe v2)
      MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v1 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.C_Nu_192 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.C_μt_194 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.C_Bt_196 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.KEnv
d_KEnv_922 a0 a1 a2 a3 = ()
data T_KEnv_922
  = C_kid_928 | C_kω_938 MAlonzo.Code.Once.LinCore.Core.T_Tm_816 |
    C_kω'7580'_948 MAlonzo.Code.Once.LinCore.Core.T_Tm_816 |
    C_k'8855'_958 T_KEnv_922 T_KEnv_922
-- Once.LinCore.CoreOpt.sub
d_sub_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_sub_970 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v7) (coe v6)
-- Once.LinCore.CoreOpt.go
d_go_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  T_KEnv_922 -> Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_go_982 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.C_lid_844
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lid_844)
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v9 v12 v13
        -> coe
             du_m2_768 (coe MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v9)
             (coe
                d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9) (coe v5)
                (coe v12) (coe v7))
             (coe
                d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                (coe v13) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v13 v14
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v15 v16
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v17 v18
                      -> coe
                           du_m2_768 (coe MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866)
                           (coe
                              d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15) (coe v17)
                              (coe v13) (coe v7))
                           (coe
                              d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v16) (coe v18)
                              (coe v14) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_ρl_872
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_ρl_872)
      MAlonzo.Code.Once.LinCore.Core.C_ρl'8315'_878
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_ρl'8315'_878)
      MAlonzo.Code.Once.LinCore.Core.C_lul_884
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lul_884)
      MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_890
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_890)
      MAlonzo.Code.Once.LinCore.Core.C_lassoc_900
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lassoc_900)
      MAlonzo.Code.Once.LinCore.Core.C_lassoc'8315'_910
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lassoc'8315'_910)
      MAlonzo.Code.Once.LinCore.Core.C_lswap_918
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lswap_918)
      MAlonzo.Code.Once.LinCore.Core.C_dup_924
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_dup_924)
      MAlonzo.Code.Once.LinCore.Core.C_drop_930
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_drop_930)
      MAlonzo.Code.Once.LinCore.Core.C_linl_938
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_linl_938)
      MAlonzo.Code.Once.LinCore.Core.C_linr_946
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_linr_946)
      MAlonzo.Code.Once.LinCore.Core.C_lcase_956 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v14 v15
               -> coe
                    du_m2_768 (coe MAlonzo.Code.Once.LinCore.Core.C_lcase_956)
                    (coe
                       d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v14) (coe v5)
                       (coe v12) (coe v7))
                    (coe
                       d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15) (coe v5)
                       (coe v13) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lzero_962
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lzero_962)
      MAlonzo.Code.Once.LinCore.Core.C_ldist_972
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_ldist_972)
      MAlonzo.Code.Once.LinCore.Core.C_lIn_978
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lIn_978)
      MAlonzo.Code.Once.LinCore.Core.C_lOutμ_984
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lOutμ_984)
      MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v8 v10 v13 v14
        -> case coe v13 of
             MAlonzo.Code.Once.LinCore.Core.C_owns_780
               -> coe
                    du_m1_786
                    (coe MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v8 v3 v13)
                    (coe
                       d_go_982 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_algE_792 (coe v8) (coe v2)
                          (coe v13))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_algE_792 (coe v8) (coe v3)
                          (coe v13))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                          (coe MAlonzo.Code.Once.LinCore.Core.du_algF_808 (coe v8) (coe v13))
                          (coe v5))
                       (coe v5) (coe v14) (coe v7))
             MAlonzo.Code.Once.LinCore.Core.C_borrows_782
               -> coe
                    du_onlyId_1034 (coe v7)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v8 v10
                       (coe MAlonzo.Code.Once.LinCore.Core.C_borrows_782) v14)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lclo_1016 v8 v9 v10 v11 v12 v13 v14 v16
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Core.C_lclo_1016 v8 v9 v10 v11 v12 v13
                v14 v16)
      MAlonzo.Code.Once.LinCore.Core.C_lapp_1030 v9 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lapp_1030 v9 v14)
      MAlonzo.Code.Once.LinCore.Core.C_lend_1040 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v15 v16
                      -> coe
                           du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_lend_1040)
                           (coe
                              d_go_982 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v2) (coe v13))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v3) (coe v13))
                              (coe v14) (coe v16) (coe v12)
                              (coe C_k'8855'_958 v7 (coe C_kid_928)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v11)
      MAlonzo.Code.Once.LinCore.Core.C_bfst_1058 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
               -> coe
                    du_subFst_1008 (coe v0) (coe v1) (coe v13) (coe v4) (coe v5)
                    (coe v3) (coe v7) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
               -> coe
                    du_subSnd_1022 (coe v0) (coe v1) (coe v14) (coe v4) (coe v5)
                    (coe v3) (coe v7) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078 v12 v13
        -> coe
             du_onlyId_1034 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078 v12 v13)
      MAlonzo.Code.Once.LinCore.Core.C_bout_1086 v11
        -> coe
             du_onlyId_1034 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.C_bout_1086 v11)
      MAlonzo.Code.Once.LinCore.Core.C_bcopy_1090
        -> coe
             du_onlyId_1034 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1090)
      MAlonzo.Code.Once.LinCore.Core.C_bapp_1102 v9 v13
        -> coe
             du_onlyId_1034 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.C_bapp_1102 v9 v13)
      MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v13 v14)
      MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v13 v14)
      MAlonzo.Code.Once.LinCore.Core.C_lev_1140
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lev_1140)
      MAlonzo.Code.Once.LinCore.Core.C_bev_1148
        -> coe du_subBev_994 (coe v4) (coe v3) (coe v7)
      MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v13 v14)
      MAlonzo.Code.Once.LinCore.Core.C_levω_1172
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_levω_1172)
      MAlonzo.Code.Once.LinCore.Core.C_lunf_1180
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lunf_1180)
      MAlonzo.Code.Once.LinCore.Core.C_lout_1186
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lout_1186)
      MAlonzo.Code.Once.LinCore.Core.C_lconst_1192 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lconst_1192 v10)
      MAlonzo.Code.Once.LinCore.Core.C_lop_1198 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_lop_1198 v8)
      MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v11 v12
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                d_go_982 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v5) (coe v4))
                (coe v11) (coe v7))
             (coe
                (\ v13 ->
                   coe
                     du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v13)
                     (coe
                        du_blk'63'_804 (coe v3) (coe v4)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v5) (coe v4))
                        (coe v13))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.subBev
d_subBev_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 -> Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_subBev_994 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_subBev_994 v3 v5 v6
du_subBev_994 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 -> Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_subBev_994 v0 v1 v2
  = case coe v2 of
      C_kid_928
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_bev_1148)
      C_kω_938 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
      C_kω'7580'_948 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v7)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                      (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v0))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866
                      (coe MAlonzo.Code.Once.LinCore.Core.C_bcopy_1090)
                      (coe MAlonzo.Code.Once.LinCore.Core.C_lid_844))
                   (coe MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_890)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.subFst
d_subFst_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_subFst_1008 v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_subFst_1008 v0 v1 v2 v4 v5 v6 v7 v8
du_subFst_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_subFst_1008 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_kid_928
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_bfst_1058 v7)
      C_k'8855'_958 v12 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v14 v15
               -> coe
                    du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_bfst_1058)
                    (coe
                       d_go_982 (coe v0) (coe v1) (coe v2) (coe v14) (coe v3) (coe v4)
                       (coe v7) (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.subSnd
d_subSnd_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_subSnd_1022 v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_subSnd_1022 v0 v1 v3 v4 v5 v6 v7 v8
du_subSnd_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_subSnd_1022 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_kid_928
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068 v7)
      C_k'8855'_958 v12 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v14 v15
               -> coe
                    du_m1_786 (coe MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068)
                    (coe
                       d_go_982 (coe v0) (coe v1) (coe v2) (coe v15) (coe v3) (coe v4)
                       (coe v7) (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.onlyId
d_onlyId_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_onlyId_1034 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_onlyId_1034 v6 v7
du_onlyId_1034 ::
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_onlyId_1034 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         C_kid_928 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.known?
d_known'63'_1228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'63'_1228 ~v0 ~v1 ~v2 v3 v4 v5 = du_known'63'_1228 v3 v4 v5
du_known'63'_1228 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'63'_1228 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v5 v8 v9
           -> coe
                du_knownAfter_1314 (coe v5)
                (coe du_known'63'_1228 (coe v5) (coe v1) (coe v8)) (coe v9)
         MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
                         -> coe
                              du_known'8855'_1278
                              (coe du_known'63'_1228 (coe v11) (coe v13) (coe v9))
                              (coe du_known'63'_1228 (coe v12) (coe v14) (coe v10))
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v11 v12 v13 v14
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_kω_938 v9)
                             (coe MAlonzo.Code.Once.LinCore.Core.C_lid_844)))
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v11 v12 v13 v14
                  -> coe
                       du_wordsKnown_1244 (coe v0) (coe v9)
                       (coe du_wordsOnly_892 (coe v0))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt._.wordsKnown
d_wordsKnown_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordsKnown_1244 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 ~v8 v9
  = du_wordsKnown_1244 v3 v7 v9
du_wordsKnown_1244 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordsKnown_1244 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_kω'7580'_948 v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_lid_844)))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt._.known⊗
d_known'8855'_1278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'8855'_1278 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 ~v12 ~v13 ~v14 v15 v16
  = du_known'8855'_1278 v15 v16
du_known'8855'_1278 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'8855'_1278 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> case coe v1 of
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                             -> case coe v7 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                                    -> case coe v9 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
                                                      (coe v3) (coe v8))
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe C_k'8855'_958 v5 v10)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866
                                                         v6 v11)))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt._.knownAfter
d_knownAfter_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_knownAfter_1314 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                  ~v12 v13 v14
  = du_knownAfter_1314 v11 v13 v14
du_knownAfter_1314 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_knownAfter_1314 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                                 (coe MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v0 v7 v2)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.SV
d_SV_1324 a0 = ()
data T_SV_1324
  = C_sv'45'unit_1326 | C_sv'45'pair_1328 T_SV_1324 T_SV_1324 |
    C_sv'45'inl_1330 T_SV_1324 | C_sv'45'inr_1332 T_SV_1324 |
    C_sv'45'var_1334 Integer | C_sv'45'int_1336 Integer |
    C_sv'45'op_1338 MAlonzo.Code.Once.LinCore.Core.T_Sig_680 T_SV_1324
-- Once.LinCore.CoreOpt.envOf
d_envOf_1340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> T_SV_1324
d_envOf_1340 ~v0 v1 = du_envOf_1340 v1
du_envOf_1340 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> T_SV_1324
du_envOf_1340 v0
  = let v1 = coe C_sv'45'var_1334 (coe (1000 :: Integer)) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.C_One_180 -> coe C_sv'45'unit_1326
         MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v2 v3
           -> coe
                C_sv'45'pair_1328 (coe du_envOf_1340 (coe v2))
                (coe du_envOf_1340 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.internalSem
d_internalSem_1350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_internalSem_1350 ~v0 ~v1 ~v2 v3 = du_internalSem_1350 v3
du_internalSem_1350 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_internalSem_1350 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.SigOp.Info.C_primV_96 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.pureSig
d_pureSig_1352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> Bool
d_pureSig_1352 ~v0 v1 = du_pureSig_1352 v1
du_pureSig_1352 :: MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> Bool
du_pureSig_1352 v0
  = coe
      du_internalSem_1350
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)))
-- Once.LinCore.CoreOpt.sev
d_sev_1364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  T_SV_1324 -> T_SV_1324 -> Maybe T_SV_1324
d_sev_1364 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_sev_1364 v2 v3 v4 v5 v6 v7
du_sev_1364 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  T_SV_1324 -> T_SV_1324 -> Maybe T_SV_1324
du_sev_1364 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.C_lid_844
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
         MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v8 v11 v12
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe
                   du_sev_1364 (coe v0) (coe v1) (coe v8) (coe v12) (coe v4) (coe v5))
                (coe du_sev_1364 (coe v0) (coe v8) (coe v2) (coe v11) (coe v4))
         MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v12 v13
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v14 v15
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v16 v17
                         -> case coe v5 of
                              C_sv'45'pair_1328 v18 v19
                                -> coe
                                     du_m2_768 (coe C_sv'45'pair_1328)
                                     (coe
                                        du_sev_1364 (coe v0) (coe v14) (coe v16) (coe v12) (coe v4)
                                        (coe v18))
                                     (coe
                                        du_sev_1364 (coe v0) (coe v15) (coe v17) (coe v13) (coe v4)
                                        (coe v19))
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_ρl_872
           -> case coe v5 of
                C_sv'45'pair_1328 v9 v10
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v9)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_ρl'8315'_878
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'pair_1328 (coe v5) (coe C_sv'45'unit_1326))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lul_884
           -> case coe v5 of
                C_sv'45'pair_1328 v9 v10
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v10)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_890
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'pair_1328 (coe C_sv'45'unit_1326) (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lassoc_900
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
                  -> case coe v11 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v15 v16
                                -> case coe v16 of
                                     MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v17 v18
                                       -> case coe v5 of
                                            C_sv'45'pair_1328 v19 v20
                                              -> case coe v19 of
                                                   C_sv'45'pair_1328 v21 v22
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             C_sv'45'pair_1328 (coe v21)
                                                             (coe
                                                                C_sv'45'pair_1328 (coe v22)
                                                                (coe v20)))
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lassoc'8315'_910
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
                  -> case coe v12 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v15 v16
                                -> case coe v15 of
                                     MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v17 v18
                                       -> case coe v5 of
                                            C_sv'45'pair_1328 v19 v20
                                              -> case coe v20 of
                                                   C_sv'45'pair_1328 v21 v22
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             C_sv'45'pair_1328
                                                             (coe
                                                                C_sv'45'pair_1328 (coe v19)
                                                                (coe v21))
                                                             (coe v22))
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lswap_918
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v12 v13
                         -> case coe v5 of
                              C_sv'45'pair_1328 v14 v15
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe C_sv'45'pair_1328 (coe v15) (coe v14))
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_dup_924
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'pair_1328 (coe v5) (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_drop_930
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_sv'45'unit_1326)
         MAlonzo.Code.Once.LinCore.Core.C_linl_938
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'inl_1330 (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_linr_946
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'inr_1332 (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lcase_956 v11 v12
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v13 v14
                  -> case coe v5 of
                       C_sv'45'inl_1330 v15
                         -> coe
                              du_sev_1364 (coe v0) (coe v13) (coe v2) (coe v11) (coe v4)
                              (coe v15)
                       C_sv'45'inr_1332 v15
                         -> coe
                              du_sev_1364 (coe v0) (coe v14) (coe v2) (coe v12) (coe v4)
                              (coe v15)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_ldist_972
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
                  -> case coe v12 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v15 v16
                                -> case coe v15 of
                                     MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v17 v18
                                       -> case coe v16 of
                                            MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v19 v20
                                              -> case coe v5 of
                                                   C_sv'45'pair_1328 v21 v22
                                                     -> case coe v22 of
                                                          C_sv'45'inl_1330 v23
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                 (coe
                                                                    C_sv'45'inl_1330
                                                                    (coe
                                                                       C_sv'45'pair_1328 (coe v21)
                                                                       (coe v23)))
                                                          C_sv'45'inr_1332 v23
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                 (coe
                                                                    C_sv'45'inr_1332
                                                                    (coe
                                                                       C_sv'45'pair_1328 (coe v21)
                                                                       (coe v23)))
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lend_1040 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v14 v15
                         -> case coe v5 of
                              C_sv'45'pair_1328 v16 v17
                                -> coe
                                     du_m1_786 (coe C_sv'45'pair_1328 (coe v16))
                                     (coe
                                        du_sev_1364
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0)
                                           (coe v12))
                                        (coe v13) (coe v15) (coe v11)
                                        (coe C_sv'45'pair_1328 (coe v4) (coe v16)) (coe v17))
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v10
           -> coe
                du_sev_1364 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180) (coe v1)
                (coe v2) (coe v10) (coe C_sv'45'unit_1326) (coe v5)
         MAlonzo.Code.Once.LinCore.Core.C_bfst_1058 v11
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v12 v13
                  -> case coe v4 of
                       C_sv'45'pair_1328 v14 v15
                         -> coe
                              du_sev_1364 (coe v12) (coe v1) (coe v2) (coe v11) (coe v14)
                              (coe v5)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068 v11
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v12 v13
                  -> case coe v4 of
                       C_sv'45'pair_1328 v14 v15
                         -> coe
                              du_sev_1364 (coe v13) (coe v1) (coe v2) (coe v11) (coe v15)
                              (coe v5)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078 v11 v12
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v13 v14
                  -> case coe v4 of
                       C_sv'45'inl_1330 v15
                         -> coe
                              du_sev_1364 (coe v13) (coe v1) (coe v2) (coe v11) (coe v15)
                              (coe v5)
                       C_sv'45'inr_1332 v15
                         -> coe
                              du_sev_1364 (coe v14) (coe v1) (coe v2) (coe v12) (coe v15)
                              (coe v5)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_bcopy_1090
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
         MAlonzo.Code.Once.LinCore.Core.C_lconst_1192 v9
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.C_Bt_196 v10
                  -> case coe v10 of
                       MAlonzo.Code.Once.LinCore.Flat.C_int_48
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe C_sv'45'int_1336 (coe v9))
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.C_lop_1198 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_pureSig_1352 (coe v7))
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe C_sv'45'op_1338 (coe v7) (coe v5)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v6)
-- Once.LinCore.CoreOpt.isAddSem
d_isAddSem_1536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isAddSem_1536 ~v0 ~v1 ~v2 v3 = du_isAddSem_1536 v3
du_isAddSem_1536 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isAddSem_1536 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> case coe v4 of
                       MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v8 v9
                         -> case coe v8 of
                              MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v11
                                -> case coe v11 of
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v15
                                       -> case coe v2 of
                                            MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v16 v17
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                     -> case coe v9 of
                                                          MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v19
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v23
                                                                   -> case coe v23 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> coe
                                                                               MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.isAdd
d_isAdd_1538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> Bool
d_isAdd_1538 ~v0 v1 = du_isAdd_1538 v1
du_isAdd_1538 :: MAlonzo.Code.Once.LinCore.Core.T_Sig_680 -> Bool
du_isAdd_1538 v0
  = coe
      du_isAddSem_1536
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)))
-- Once.LinCore.CoreOpt.isIntList
d_isIntList_1542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 -> Bool
d_isIntList_1542 ~v0 v1 = du_isIntList_1542 v1
du_isIntList_1542 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 -> Bool
du_isIntList_1542 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.C_Kone_138
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 v4 v5
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.C_Kb_142 v6
                                -> case coe v6 of
                                     MAlonzo.Code.Once.LinCore.Flat.C_int_48
                                       -> case coe v5 of
                                            MAlonzo.Code.Once.LinCore.Core.C_Idf_136
                                              -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.isInt
d_isInt_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> Bool
d_isInt_1544 ~v0 v1 = du_isInt_1544 v1
du_isInt_1544 :: MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> Bool
du_isInt_1544 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.C_Bt_196 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Flat.C_int_48
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.constOf
d_constOf_1546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_SV_1324 -> Maybe Integer
d_constOf_1546 ~v0 v1 = du_constOf_1546 v1
du_constOf_1546 :: Maybe T_SV_1324 -> Maybe Integer
du_constOf_1546 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                C_sv'45'int_1336 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.addOf
d_addOf_1550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_SV_1324 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_addOf_1550 ~v0 v1 = du_addOf_1550 v1
du_addOf_1550 ::
  Maybe T_SV_1324 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_addOf_1550 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                C_sv'45'op_1338 v3 v4
                  -> case coe v4 of
                       C_sv'45'pair_1328 v5 v6
                         -> case coe v5 of
                              C_sv'45'var_1334 v7
                                -> case coe v7 of
                                     0 -> case coe v6 of
                                            C_sv'45'var_1334 v8
                                              -> case coe v8 of
                                                   1 -> coe
                                                          du_addIf_1558 (coe v3)
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                                          (coe du_isAdd_1538 (coe v3))
                                                   _ | coe geqInt (coe v8) (coe (1 :: Integer)) ->
                                                       coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     1 -> case coe v6 of
                                            C_sv'45'var_1334 v8
                                              -> case coe v8 of
                                                   0 -> coe
                                                          du_addIf_1574 (coe v3)
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                                          (coe du_isAdd_1538 (coe v3))
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt._.addIf
d_addIf_1558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  Bool -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_addIf_1558 ~v0 ~v1 v2 v3 v4 = du_addIf_1558 v2 v3 v4
du_addIf_1558 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  Bool -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_addIf_1558 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt._.addIf
d_addIf_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  Bool -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_addIf_1574 ~v0 ~v1 v2 v3 v4 = du_addIf_1574 v2 v3 v4
du_addIf_1574 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  Bool -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_addIf_1574 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.whenB
d_whenB_1586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_whenB_1586 ~v0 ~v1 v2 v3 = du_whenB_1586 v2 v3
du_whenB_1586 :: Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_whenB_1586 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.sumFold?
d_sumFold'63'_1600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sumFold'63'_1600 ~v0 ~v1 v2 v3 v4 v5
  = du_sumFold'63'_1600 v2 v3 v4 v5
du_sumFold'63'_1600 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sumFold'63'_1600 v0 v1 v2 v3
  = coe
      du_whenB_1586
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isIntList_1542 (coe v2)) (coe du_isInt_1544 (coe v1)))
      (coe
         du_m2_768 (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32)
         (coe
            du_constOf_1546
            (coe
               du_sev_1364 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v2) (coe v1))
               (coe v1) (coe v3) (coe du_envOf_1340 (coe v0))
               (coe C_sv'45'inl_1330 (coe C_sv'45'unit_1326))))
         (coe
            du_addOf_1550
            (coe
               du_sev_1364 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v2) (coe v1))
               (coe v1) (coe v3) (coe du_envOf_1340 (coe v0))
               (coe
                  C_sv'45'inr_1332
                  (coe
                     C_sv'45'pair_1328 (coe C_sv'45'var_1334 (coe (0 :: Integer)))
                     (coe C_sv'45'var_1334 (coe (1 :: Integer))))))))
-- Once.LinCore.CoreOpt.relamω
d_relamω_1634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_relamω_1634 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11
  = du_relamω_1634 v0 v1 v4 v5 v6 v7 v8 v9 v10 v11
du_relamω_1634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_relamω_1634 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
               -> case coe v12 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                      -> coe
                           du_pick_1664 (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                           (coe v8) (coe v11) (coe v14)
                           (coe
                              d_sub_970 (coe v0) (coe v1) (coe v3) (coe v11) (coe v4) (coe v5)
                              (coe v13) (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v3
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v6 v7) v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt._.pickG
d_pickG_1656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_pickG_1656 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 v9 v10 v11 ~v12 v13
             v14 v15
  = du_pickG_1656 v5 v8 v9 v10 v11 v13 v14 v15
du_pickG_1656 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_pickG_1656 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v4
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v6 v8) v5
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v0
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v1 v2) v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt._.pick
d_pick_1664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  T_KEnv_922 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_pick_1664 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 ~v12 v13 v14
  = du_pick_1664 v4 v5 v6 v7 v8 v9 v10 v11 v13 v14
du_pick_1664 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_pick_1664 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             du_pickG_1656 (coe v1) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
             (coe v10)
             (coe du_gd'63'_882 (coe v7) (coe v2) (coe v3) (coe v0) (coe v10))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v1
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v4 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.lamω′
d_lamω'8242'_1688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_lamω'8242'_1688 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'8242'_1688 v3 v4 v5 v6 v7 v8 v9
du_lamω'8242'_1688 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lamω'8242'_1688 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_pickN_1702 (coe v4) (coe v5) (coe v6)
      (coe du_gd'63'_882 (coe v1) (coe v2) (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt._.pickN
d_pickN_1702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_pickN_1702 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_pickN_1702 v7 v8 v9 v10
du_pickN_1702 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_pickN_1702 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.lamωᶜ′
d_lamω'7580''8242'_1720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_lamω'7580''8242'_1720 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'7580''8242'_1720 v3 v4 v5 v6 v7 v8 v9
du_lamω'7580''8242'_1720 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lamω'7580''8242'_1720 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_pickN_1734 (coe v4) (coe v5) (coe v6)
      (coe
         du_gd'63'_882 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt._.pickN
d_pickN_1734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_pickN_1734 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_pickN_1734 v7 v8 v9 v10
du_pickN_1734 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_pickN_1734 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.lam′
d_lam'8242'_1752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_lam'8242'_1752 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lam'8242'_1752 v3 v4 v5 v6 v7 v8 v9
du_lam'8242'_1752 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lam'8242'_1752 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_pickN_1766 (coe v4) (coe v5) (coe v6)
      (coe
         du_gd'63'_882 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt._.pickN
d_pickN_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_pickN_1766 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_pickN_1766 v7 v8 v9 v10
du_pickN_1766 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_pickN_1766 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.iter′
d_iter'8242'_1780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_iter'8242'_1780 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_iter'8242'_1780 v2 v3 v4 v5 v6 v7
du_iter'8242'_1780 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_iter'8242'_1780 v0 v1 v2 v3 v4 v5
  = coe
      du_pickN_1792 (coe v3) (coe v4) (coe v5)
      (coe
         du_blk'63'_804 (coe v0) (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v2) (coe v1))
         (coe v5))
-- Once.LinCore.CoreOpt._.pickN
d_pickN_1792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_pickN_1792 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_pickN_1792 v5 v6 v7 v8
du_pickN_1792 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_pickN_1792 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.opt
d_opt_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_opt_1804 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v7 v10 v11
        -> coe
             du_optComp_1816 (coe v0) (coe v1) (coe v3) (coe v7) (coe v4)
             (coe
                d_opt_1804 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_opt_1804 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866
                           (d_opt_1804
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_opt_1804
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_lcase_956 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_lcase_956
                    (d_opt_1804
                       (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_opt_1804
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v6 v8 v11 v12
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v6 v8 v11
             (d_opt_1804
                (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.du_algE_792 (coe v6) (coe v8)
                   (coe v11))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                   (coe MAlonzo.Code.Once.LinCore.Core.du_algF_808 (coe v6) (coe v11))
                   (coe v4))
                (coe v4) (coe v12))
      MAlonzo.Code.Once.LinCore.Core.C_lend_1040 v10
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C_lend_1040
                           (d_opt_1804
                              (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v2) (coe v11))
                              (coe v12) (coe v14) (coe v10))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v9
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_blift_1048
             (d_opt_1804
                (coe v0) (coe v1) (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                (coe v3) (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.C_bfst_1058 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bfst_1058
                    (d_opt_1804
                       (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068
                    (d_opt_1804
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078
                    (d_opt_1804
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_opt_1804
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_bout_1086 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C_μt_194 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bout_1086
                    (d_opt_1804
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v10) (coe v2))
                       (coe v3) (coe v4) (coe v9))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v13 v14 v15 v16
               -> coe
                    du_lam'8242'_1752 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1804 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v3) (coe v15))
                       (coe v16) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v13 v14 v15 v16
               -> coe
                    du_lamω'8242'_1688 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1804 (coe v0) (coe v1) (coe v3) (coe v15) (coe v16)
                       (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v13 v14 v15 v16
               -> coe
                    du_lamω'7580''8242'_1720 (coe v14) (coe v3) (coe v15) (coe v16)
                    (coe v11) (coe v12)
                    (coe
                       d_opt_1804 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v3) (coe v15))
                       (coe v16) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v9 v10
        -> coe
             du_iter'8242'_1780 (coe v2) (coe v3) (coe v4) (coe v9) (coe v10)
             (coe
                d_opt_1804 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v4) (coe v3))
                (coe v9))
      _ -> coe v5
-- Once.LinCore.CoreOpt.optComp
d_optComp_1816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_optComp_1816 v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_optComp_1816 v0 v1 v3 v4 v5 v6 v7
du_optComp_1816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_optComp_1816 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v3 v5 v6 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v13 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v15 v16 v17 v18
                  -> coe
                       du_relamω_1634 (coe v0) (coe v1) (coe v16) (coe v3) (coe v17)
                       (coe v18) (coe v13) (coe v14) (coe v6)
                       (coe du_known'63'_1228 (coe v2) (coe v3) (coe v6))
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.CoreOpt.optBody
d_optBody_1882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Body_2522 ->
  MAlonzo.Code.Once.LinCore.Core.T_Body_2522
d_optBody_1882 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.C_sg_726 v4 v5 v6 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.C_b1_2536 v13 v14
               -> coe
                    du_pickB_1894 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8)
                    (coe v13) (coe v14)
                    (coe
                       du_gd'63'_882 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v6) (coe v7))
                       (coe v8) (coe v5)
                       (coe
                          d_opt_1804 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v6) (coe v7))
                          (coe v8) (coe v13)))
             MAlonzo.Code.Once.LinCore.Core.C_bω_2548 v13 v14
               -> coe
                    du_pickB_1908 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8)
                    (coe v13) (coe v14)
                    (coe
                       du_gd'63'_882 (coe v6) (coe v7) (coe v8) (coe v5)
                       (coe
                          d_opt_1804 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8) (coe v13)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt._.pickB
d_pickB_1894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
d_pickB_1894 v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_pickB_1894 v0 v1 v3 v4 v5 v6 v7 v8
du_pickB_1894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
du_pickB_1894 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_b1_2536
             (d_opt_1804
                (coe v0) (coe v1) (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v2) (coe v3))
                (coe v4) (coe v5))
             v8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_b1_2536 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt._.pickB
d_pickB_1908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
d_pickB_1908 v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_pickB_1908 v0 v1 v3 v4 v5 v6 v7 v8
du_pickB_1908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
du_pickB_1908 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_bω_2548
             (d_opt_1804 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
             v8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_bω_2548 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.optDefs
d_optDefs_1914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550
d_optDefs_1914 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.C_ε_2552 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.C__'9656'__2558 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'9656'__732 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C__'9656'__2558
                    (d_optDefs_1914 (coe v0) (coe v7) (coe v5))
                    (d_optBody_1882 (coe v0) (coe v7) (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
