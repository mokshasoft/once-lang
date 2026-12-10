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

module MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite where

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
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.Rewrite._.Blk
d_Blk_32 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Body
d_Body_34 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Gd
d_Gd_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_52 = erased
-- Once.LinCore.CoreOpt.Rewrite._.Gr
d_Gr_54 a0 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Hold
d_Hold_56 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Kd
d_Kd_62 a0 = ()
-- Once.LinCore.CoreOpt.Rewrite._.LF
d_LF_70 a0 = ()
-- Once.LinCore.CoreOpt.Rewrite._.LF∙
d_LF'8729'_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_72 ~v0 = du_LF'8729'_72
du_LF'8729'_72 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_72
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.CoreOpt.Rewrite._.LTm
d_LTm_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_74 = erased
-- Once.LinCore.CoreOpt.Rewrite._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Sig
d_Sig_102 a0 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Rewrite._.Sig.info
d_info_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Rewrite._.Sig.sA
d_sA_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Rewrite._.Sig.sB
d_sB_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Rewrite.m2
d_m2_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_m2_770 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_m2_770 v4 v5 v6
du_m2_770 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_m2_770 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v3 v4)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.m1
d_m1_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> () -> (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> Maybe AgdaAny
d_m1_788 ~v0 ~v1 ~v2 v3 v4 = du_m1_788 v3 v4
du_m1_788 :: (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> Maybe AgdaAny
du_m1_788 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.blk?
d_blk'63'_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_blk'63'_806 ~v0 ~v1 v2 v3 v4 v5 = du_blk'63'_806 v2 v3 v4 v5
du_blk'63'_806 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_blk'63'_806 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
        -> coe
             du_m2_770
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234)
             (coe du_blk'63'_806 (coe v0) (coe v5) (coe v2) (coe v8))
             (coe du_blk'63'_806 (coe v0) (coe v1) (coe v5) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                      -> coe
                           du_m2_770
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250)
                           (coe du_blk'63'_806 (coe v0) (coe v11) (coe v13) (coe v9))
                           (coe du_blk'63'_806 (coe v0) (coe v12) (coe v14) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ_1256)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ'8315'_1262)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'assoc_1284)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'assoc'8315'_1294)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'swap_1302)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'dup_1308)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inl_1322)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v8 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
               -> coe
                    du_m2_770
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344)
                    (coe du_blk'63'_806 (coe v0) (coe v10) (coe v2) (coe v8))
                    (coe du_blk'63'_806 (coe v0) (coe v11) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'zero_1350)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'dist_1360)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'in_1366)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'out_1372)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v4 v6 v9 v10 v11
        -> coe
             du_m1_788
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'cata_1390)
             (coe
                du_blk'63'_806
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v4) (coe v6)
                   (coe v10))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v4)
                      (coe v10))
                   (coe v2))
                (coe v2) (coe v11))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v4 v5 v6 v7 v8 v9 v10 v12
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'clo_1410)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v5 v10
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'app_1424)
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                      -> coe
                           du_m1_788
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lend_1436)
                           (coe
                              du_blk'63'_806
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v9))
                              (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
        -> coe
             du_m1_788
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446)
             (coe
                du_blk'63'_806
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                (coe v2) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> coe
                    du_m1_788
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'fst_1458)
                    (coe du_blk'63'_806 (coe v9) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> coe
                    du_m1_788
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470)
                    (coe du_blk'63'_806 (coe v10) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
               -> coe
                    du_m2_770
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'caseE_1484)
                    (coe du_blk'63'_806 (coe v10) (coe v1) (coe v2) (coe v8))
                    (coe du_blk'63'_806 (coe v11) (coe v1) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v8
               -> coe
                    du_m1_788
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bout_1494)
                    (coe
                       du_blk'63'_806
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v8)
                          (coe v0))
                       (coe v1) (coe v2) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v5 v9
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bapp_1510)
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lam_1526)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω_1542)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v10 v11 v12 v13
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ev_1550)
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v7 v8 v9 v10
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bev_1556)
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v9 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω'7580'_1572)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v10 v11 v12 v13
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'evω_1580)
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'unf_1588)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'nout_1594)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'const_1602)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'op_1608)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v7 v8
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.gd?
d_gd'63'_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe AgdaAny
d_gd'63'_884 ~v0 ~v1 v2 v3 v4 v5 v6 = du_gd'63'_884 v2 v3 v4 v5 v6
du_gd'63'_884 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe AgdaAny
du_gd'63'_884 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe du_blk'63'_806 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.wordsOnly
d_wordsOnly_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_wordsOnly_894 ~v0 v1 = du_wordsOnly_894 v1
du_wordsOnly_894 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_wordsOnly_894 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_wordsOnly_894 (coe v1)) (coe du_wordsOnly_894 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_wordsOnly_894 (coe v1)) (coe du_wordsOnly_894 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v1 v2
        -> coe du_wordsOnly_894 (coe v2)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v1 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.KEnv
d_KEnv_924 a0 a1 a2 a3 = ()
data T_KEnv_924
  = C_kid_930 |
    C_kω_940 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_kω'7580'_950 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_k'8855'_960 T_KEnv_924 T_KEnv_924
-- Once.LinCore.CoreOpt.Rewrite.sub
d_sub_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_sub_972 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v7) (coe v6)
-- Once.LinCore.CoreOpt.Rewrite.go
d_go_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_KEnv_924 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_go_984 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v9 v12 v13
        -> coe
             du_m2_770
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v9)
             (coe
                d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9) (coe v5)
                (coe v12) (coe v7))
             (coe
                d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                (coe v13) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v13 v14
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                      -> coe
                           du_m2_770
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868)
                           (coe
                              d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15) (coe v17)
                              (coe v13) (coe v7))
                           (coe
                              d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v16) (coe v18)
                              (coe v14) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
               -> coe
                    du_m2_770 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958)
                    (coe
                       d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v14) (coe v5)
                       (coe v12) (coe v7))
                    (coe
                       d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15) (coe v5)
                       (coe v13) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v8 v10 v13 v14 v15
        -> case coe v14 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    du_m1_788
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v8 v3 v13 v14)
                    (coe
                       d_go_984 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v8) (coe v2)
                          (coe v14))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v8) (coe v3)
                          (coe v14))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v8)
                             (coe v14))
                          (coe v5))
                       (coe v5) (coe v15) (coe v7))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
               -> coe
                    du_onlyId_1036 (coe v7)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v8 v10 v13
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v15)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v8 v9 v10 v11 v12 v13 v14 v16
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v8 v9 v10 v11 v12
                v13 v14 v16)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v9 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v9 v14)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                      -> coe
                           du_m1_788 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044)
                           (coe
                              d_go_984 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                                 (coe v13))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                                 (coe v13))
                              (coe v14) (coe v16) (coe v12)
                              (coe C_k'8855'_960 v7 (coe C_kid_930)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v11
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v11)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> coe
                    du_subFst_1010 (coe v0) (coe v1) (coe v13) (coe v4) (coe v5)
                    (coe v3) (coe v7) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> coe
                    du_subSnd_1024 (coe v0) (coe v1) (coe v14) (coe v4) (coe v5)
                    (coe v3) (coe v7) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v12 v13
        -> coe
             du_onlyId_1036 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v12 v13)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v11
        -> coe
             du_onlyId_1036 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v11)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
        -> coe
             du_onlyId_1036 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v9 v13
        -> coe
             du_onlyId_1036 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v9 v13)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v13 v14)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v13 v14)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
        -> coe du_subBev_996 (coe v4) (coe v3) (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v13 v14
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v13 v14)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v10
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v10)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v11 v12
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                d_go_984 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v5)
                   (coe v4))
                (coe v11) (coe v7))
             (coe
                (\ v13 ->
                   coe
                     du_m1_788
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v13)
                     (coe
                        du_blk'63'_806 (coe v3) (coe v4)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v5)
                           (coe v4))
                        (coe v13))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.subBev
d_subBev_996 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_subBev_996 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_subBev_996 v3 v5 v6
du_subBev_996 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_subBev_996 v0 v1 v2
  = case coe v2 of
      C_kid_930
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152)
      C_kω_940 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
      C_kω'7580'_950 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                   (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v0))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.subFst
d_subFst_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_subFst_1010 v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_subFst_1010 v0 v1 v2 v4 v5 v6 v7 v8
du_subFst_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_subFst_1010 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_kid_930
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v7)
      C_k'8855'_960 v12 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> coe
                    du_m1_788 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062)
                    (coe
                       d_go_984 (coe v0) (coe v1) (coe v2) (coe v14) (coe v3) (coe v4)
                       (coe v7) (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.subSnd
d_subSnd_1024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_subSnd_1024 v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_subSnd_1024 v0 v1 v3 v4 v5 v6 v7 v8
du_subSnd_1024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_subSnd_1024 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_kid_930
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v7)
      C_k'8855'_960 v12 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> coe
                    du_m1_788 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072)
                    (coe
                       d_go_984 (coe v0) (coe v1) (coe v2) (coe v15) (coe v3) (coe v4)
                       (coe v7) (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.onlyId
d_onlyId_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_onlyId_1036 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_onlyId_1036 v6 v7
du_onlyId_1036 ::
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_onlyId_1036 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         C_kid_930 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Rewrite.known?
d_known'63'_1234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'63'_1234 ~v0 ~v1 ~v2 v3 v4 v5 = du_known'63'_1234 v3 v4 v5
du_known'63'_1234 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'63'_1234 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
           -> coe
                du_knownAfter_1320 (coe v5)
                (coe du_known'63'_1234 (coe v5) (coe v1) (coe v8)) (coe v9)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              du_known'8855'_1284
                              (coe du_known'63'_1234 (coe v11) (coe v13) (coe v9))
                              (coe du_known'63'_1234 (coe v12) (coe v14) (coe v10))
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_kω_940 v9)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe
                       du_wordsKnown_1250 (coe v0) (coe v9)
                       (coe du_wordsOnly_894 (coe v0))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Rewrite._.wordsKnown
d_wordsKnown_1250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordsKnown_1250 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 ~v8 v9
  = du_wordsKnown_1250 v3 v7 v9
du_wordsKnown_1250 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordsKnown_1250 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe C_kω'7580'_950 v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Rewrite._.known⊗
d_known'8855'_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'8855'_1284 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 ~v12 ~v13 ~v14 v15 v16
  = du_known'8855'_1284 v15 v16
du_known'8855'_1284 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'8855'_1284 v0 v1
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
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                      (coe v3) (coe v8))
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe C_k'8855'_960 v5 v10)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                         v6 v11)))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite._.knownAfter
d_knownAfter_1320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_knownAfter_1320 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                  ~v12 v13 v14
  = du_knownAfter_1320 v11 v13 v14
du_knownAfter_1320 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_knownAfter_1320 v0 v1 v2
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
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0 v7
                                    v2)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.SV
d_SV_1330 a0 = ()
data T_SV_1330
  = C_sv'45'unit_1332 | C_sv'45'pair_1334 T_SV_1330 T_SV_1330 |
    C_sv'45'inl_1336 T_SV_1330 | C_sv'45'inr_1338 T_SV_1330 |
    C_sv'45'var_1340 Integer | C_sv'45'int_1342 Integer |
    C_sv'45'op_1344 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
                    T_SV_1330
-- Once.LinCore.CoreOpt.Rewrite.envOf
d_envOf_1346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_SV_1330
d_envOf_1346 ~v0 v1 = du_envOf_1346 v1
du_envOf_1346 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_SV_1330
du_envOf_1346 v0
  = let v1 = coe C_sv'45'var_1340 (coe (1000 :: Integer)) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe C_sv'45'unit_1332
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> coe
                C_sv'45'pair_1334 (coe du_envOf_1346 (coe v2))
                (coe du_envOf_1346 (coe v3))
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Rewrite.internalSem
d_internalSem_1356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_internalSem_1356 ~v0 ~v1 ~v2 v3 = du_internalSem_1356 v3
du_internalSem_1356 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_internalSem_1356 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.SigOp.Info.C_primV_96 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Rewrite.pureSig
d_pureSig_1358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureSig_1358 ~v0 v1 = du_pureSig_1358 v1
du_pureSig_1358 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureSig_1358 v0
  = coe
      du_internalSem_1356
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.CoreOpt.Rewrite.sev
d_sev_1370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SV_1330 -> T_SV_1330 -> Maybe T_SV_1330
d_sev_1370 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_sev_1370 v2 v3 v4 v5 v6 v7
du_sev_1370 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_SV_1330 -> T_SV_1330 -> Maybe T_SV_1330
du_sev_1370 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                (coe
                   du_sev_1370 (coe v0) (coe v1) (coe v8) (coe v12) (coe v4) (coe v5))
                (coe du_sev_1370 (coe v0) (coe v8) (coe v2) (coe v11) (coe v4))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> case coe v5 of
                              C_sv'45'pair_1334 v18 v19
                                -> coe
                                     du_m2_770 (coe C_sv'45'pair_1334)
                                     (coe
                                        du_sev_1370 (coe v0) (coe v14) (coe v16) (coe v12) (coe v4)
                                        (coe v18))
                                     (coe
                                        du_sev_1370 (coe v0) (coe v15) (coe v17) (coe v13) (coe v4)
                                        (coe v19))
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> case coe v5 of
                C_sv'45'pair_1334 v9 v10
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v9)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'pair_1334 (coe v5) (coe C_sv'45'unit_1332))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> case coe v5 of
                C_sv'45'pair_1334 v9 v10
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v10)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'pair_1334 (coe C_sv'45'unit_1332) (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v11 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                -> case coe v16 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                                       -> case coe v5 of
                                            C_sv'45'pair_1334 v19 v20
                                              -> case coe v19 of
                                                   C_sv'45'pair_1334 v21 v22
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             C_sv'45'pair_1334 (coe v21)
                                                             (coe
                                                                C_sv'45'pair_1334 (coe v22)
                                                                (coe v20)))
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v12 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                -> case coe v15 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                                       -> case coe v5 of
                                            C_sv'45'pair_1334 v19 v20
                                              -> case coe v20 of
                                                   C_sv'45'pair_1334 v21 v22
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe
                                                             C_sv'45'pair_1334
                                                             (coe
                                                                C_sv'45'pair_1334 (coe v19)
                                                                (coe v21))
                                                             (coe v22))
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> case coe v5 of
                              C_sv'45'pair_1334 v14 v15
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe C_sv'45'pair_1334 (coe v15) (coe v14))
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'pair_1334 (coe v5) (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_sv'45'unit_1332)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'inl_1336 (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_sv'45'inr_1338 (coe v5))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> case coe v5 of
                       C_sv'45'inl_1336 v15
                         -> coe
                              du_sev_1370 (coe v0) (coe v13) (coe v2) (coe v11) (coe v4)
                              (coe v15)
                       C_sv'45'inr_1338 v15
                         -> coe
                              du_sev_1370 (coe v0) (coe v14) (coe v2) (coe v12) (coe v4)
                              (coe v15)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v12 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
                                -> case coe v15 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                                       -> case coe v16 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                              -> case coe v5 of
                                                   C_sv'45'pair_1334 v21 v22
                                                     -> case coe v22 of
                                                          C_sv'45'inl_1336 v23
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                 (coe
                                                                    C_sv'45'inl_1336
                                                                    (coe
                                                                       C_sv'45'pair_1334 (coe v21)
                                                                       (coe v23)))
                                                          C_sv'45'inr_1338 v23
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                 (coe
                                                                    C_sv'45'inr_1338
                                                                    (coe
                                                                       C_sv'45'pair_1334 (coe v21)
                                                                       (coe v23)))
                                                          _ -> coe v6
                                                   _ -> coe v6
                                            _ -> coe v6
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> case coe v5 of
                              C_sv'45'pair_1334 v16 v17
                                -> coe
                                     du_m1_788 (coe C_sv'45'pair_1334 (coe v16))
                                     (coe
                                        du_sev_1370
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                           (coe v0) (coe v12))
                                        (coe v13) (coe v15) (coe v11)
                                        (coe C_sv'45'pair_1334 (coe v4) (coe v16)) (coe v17))
                              _ -> coe v6
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
           -> coe
                du_sev_1370 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe v1) (coe v2) (coe v10) (coe C_sv'45'unit_1332) (coe v5)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v11
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v4 of
                       C_sv'45'pair_1334 v14 v15
                         -> coe
                              du_sev_1370 (coe v12) (coe v1) (coe v2) (coe v11) (coe v14)
                              (coe v5)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v4 of
                       C_sv'45'pair_1334 v14 v15
                         -> coe
                              du_sev_1370 (coe v13) (coe v1) (coe v2) (coe v11) (coe v15)
                              (coe v5)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v11 v12
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> case coe v4 of
                       C_sv'45'inl_1336 v15
                         -> coe
                              du_sev_1370 (coe v13) (coe v1) (coe v2) (coe v11) (coe v15)
                              (coe v5)
                       C_sv'45'inr_1338 v15
                         -> coe
                              du_sev_1370 (coe v14) (coe v1) (coe v2) (coe v12) (coe v15)
                              (coe v5)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v9
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v10
                  -> case coe v10 of
                       MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe C_sv'45'int_1342 (coe v9))
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_pureSig_1358 (coe v7))
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe C_sv'45'op_1344 (coe v7) (coe v5)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v6)
-- Once.LinCore.CoreOpt.Rewrite.isAddSem
d_isAddSem_1542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isAddSem_1542 ~v0 ~v1 ~v2 v3 = du_isAddSem_1542 v3
du_isAddSem_1542 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isAddSem_1542 v0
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
-- Once.LinCore.CoreOpt.Rewrite.isAdd
d_isAdd_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isAdd_1544 ~v0 v1 = du_isAdd_1544 v1
du_isAdd_1544 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isAdd_1544 v0
  = coe
      du_isAddSem_1542
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.CoreOpt.Rewrite.isIntList
d_isIntList_1548 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isIntList_1548 ~v0 v1 = du_isIntList_1548 v1
du_isIntList_1548 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isIntList_1548 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v3 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v4 v5
                         -> case coe v4 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v6
                                -> case coe v6 of
                                     MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                       -> case coe v5 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
                                              -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Rewrite.isInt
d_isInt_1550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isInt_1550 ~v0 v1 = du_isInt_1550 v1
du_isInt_1550 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isInt_1550 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Rewrite.constOf
d_constOf_1552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_SV_1330 -> Maybe Integer
d_constOf_1552 ~v0 v1 = du_constOf_1552 v1
du_constOf_1552 :: Maybe T_SV_1330 -> Maybe Integer
du_constOf_1552 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                C_sv'45'int_1342 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Rewrite.addIf
d_addIf_1556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_addIf_1556 ~v0 v1 v2 v3 = du_addIf_1556 v1 v2 v3
du_addIf_1556 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool -> Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_addIf_1556 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Rewrite.addOf
d_addOf_1566 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_SV_1330 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_addOf_1566 ~v0 v1 = du_addOf_1566 v1
du_addOf_1566 ::
  Maybe T_SV_1330 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_addOf_1566 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                C_sv'45'op_1344 v3 v4
                  -> case coe v4 of
                       C_sv'45'pair_1334 v5 v6
                         -> case coe v5 of
                              C_sv'45'var_1340 v7
                                -> case coe v7 of
                                     0 -> case coe v6 of
                                            C_sv'45'var_1340 v8
                                              -> case coe v8 of
                                                   1 -> coe
                                                          du_addIf_1556 (coe v3)
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                                          (coe du_isAdd_1544 (coe v3))
                                                   _ | coe geqInt (coe v8) (coe (1 :: Integer)) ->
                                                       coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     1 -> case coe v6 of
                                            C_sv'45'var_1340 v8
                                              -> case coe v8 of
                                                   0 -> coe
                                                          du_addIf_1556 (coe v3)
                                                          (coe
                                                             MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                                          (coe du_isAdd_1544 (coe v3))
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.CoreOpt.Rewrite.whenB
d_whenB_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_whenB_1574 ~v0 ~v1 v2 v3 = du_whenB_1574 v2 v3
du_whenB_1574 :: Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_whenB_1574 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Rewrite.sumFold?
d_sumFold'63'_1588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sumFold'63'_1588 ~v0 ~v1 v2 v3 v4 v5
  = du_sumFold'63'_1588 v2 v3 v4 v5
du_sumFold'63'_1588 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sumFold'63'_1588 v0 v1 v2 v3
  = coe
      du_whenB_1574
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_isIntList_1548 (coe v2)) (coe du_isInt_1550 (coe v1)))
      (coe
         du_m2_770 (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32)
         (coe
            du_constOf_1552
            (coe
               du_sev_1370 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v2)
                  (coe v1))
               (coe v1) (coe v3) (coe du_envOf_1346 (coe v0))
               (coe C_sv'45'inl_1336 (coe C_sv'45'unit_1332))))
         (coe
            du_addOf_1566
            (coe
               du_sev_1370 (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v2)
                  (coe v1))
               (coe v1) (coe v3) (coe du_envOf_1346 (coe v0))
               (coe
                  C_sv'45'inr_1338
                  (coe
                     C_sv'45'pair_1334 (coe C_sv'45'var_1340 (coe (0 :: Integer)))
                     (coe C_sv'45'var_1340 (coe (1 :: Integer))))))))
-- Once.LinCore.CoreOpt.Rewrite.relamω
d_relamω_1622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_relamω_1622 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11
  = du_relamω_1622 v0 v1 v4 v5 v6 v7 v8 v9 v10 v11
du_relamω_1622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_relamω_1622 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
               -> case coe v12 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                      -> coe
                           du_pick_1652 (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
                           (coe v8) (coe v11) (coe v14)
                           (coe
                              d_sub_972 (coe v0) (coe v1) (coe v3) (coe v11) (coe v4) (coe v5)
                              (coe v13) (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v3
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v6 v7) v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite._.pickG
d_pickG_1644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickG_1644 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8 v9 v10 v11 ~v12 v13
             v14 v15
  = du_pickG_1644 v5 v8 v9 v10 v11 v13 v14 v15
du_pickG_1644 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickG_1644 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v6 v8) v5
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v1 v2) v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite._.pick
d_pick_1652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_924 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pick_1652 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 ~v12 v13 v14
  = du_pick_1652 v4 v5 v6 v7 v8 v9 v10 v11 v13 v14
du_pick_1652 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pick_1652 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             du_pickG_1644 (coe v1) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
             (coe v10)
             (coe du_gd'63'_884 (coe v7) (coe v2) (coe v3) (coe v0) (coe v10))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v4 v5) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.lamω′
d_lamω'8242'_1676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lamω'8242'_1676 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'8242'_1676 v3 v4 v5 v6 v7 v8 v9
du_lamω'8242'_1676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lamω'8242'_1676 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_pickN_1690 (coe v4) (coe v5) (coe v6)
      (coe du_gd'63'_884 (coe v1) (coe v2) (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt.Rewrite._.pickN
d_pickN_1690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickN_1690 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_pickN_1690 v7 v8 v9 v10
du_pickN_1690 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickN_1690 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.lamωᶜ′
d_lamω'7580''8242'_1708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lamω'7580''8242'_1708 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'7580''8242'_1708 v3 v4 v5 v6 v7 v8 v9
du_lamω'7580''8242'_1708 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lamω'7580''8242'_1708 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_pickN_1722 (coe v4) (coe v5) (coe v6)
      (coe
         du_gd'63'_884 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
            (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt.Rewrite._.pickN
d_pickN_1722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickN_1722 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_pickN_1722 v7 v8 v9 v10
du_pickN_1722 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickN_1722 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.lam′
d_lam'8242'_1740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_lam'8242'_1740 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lam'8242'_1740 v3 v4 v5 v6 v7 v8 v9
du_lam'8242'_1740 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lam'8242'_1740 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_pickN_1754 (coe v4) (coe v5) (coe v6)
      (coe
         du_gd'63'_884 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
            (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt.Rewrite._.pickN
d_pickN_1754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickN_1754 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_pickN_1754 v7 v8 v9 v10
du_pickN_1754 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickN_1754 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.iter′
d_iter'8242'_1768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_iter'8242'_1768 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_iter'8242'_1768 v2 v3 v4 v5 v6 v7
du_iter'8242'_1768 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_iter'8242'_1768 v0 v1 v2 v3 v4 v5
  = coe
      du_pickN_1780 (coe v3) (coe v4) (coe v5)
      (coe
         du_blk'63'_806 (coe v0) (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
            (coe v1))
         (coe v5))
-- Once.LinCore.CoreOpt.Rewrite._.pickN
d_pickN_1780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_pickN_1780 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_pickN_1780 v5 v6 v7 v8
du_pickN_1780 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_pickN_1780 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.opt
d_opt_1792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_opt_1792 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v7 v10 v11
        -> coe
             du_optComp_1804 (coe v0) (coe v1) (coe v3) (coe v7) (coe v4)
             (coe
                d_opt_1792 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_opt_1792 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_opt_1792
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_opt_1792
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_opt_1792
                       (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_opt_1792
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12 v13
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12
             (d_opt_1792
                (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v6) (coe v8)
                   (coe v12))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v6)
                      (coe v12))
                   (coe v4))
                (coe v4) (coe v13))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v10
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044
                           (d_opt_1792
                              (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                                 (coe v11))
                              (coe v12) (coe v14) (coe v10))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v9
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052
             (d_opt_1792
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_opt_1792
                       (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_opt_1792
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_opt_1792
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_opt_1792
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_opt_1792
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v10)
                          (coe v2))
                       (coe v3) (coe v4) (coe v9))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v13 v14 v15 v16
               -> coe
                    du_lam'8242'_1740 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1792 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v15))
                       (coe v16) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v13 v14 v15 v16
               -> coe
                    du_lamω'8242'_1676 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1792 (coe v0) (coe v1) (coe v3) (coe v15) (coe v16)
                       (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v13 v14 v15 v16
               -> coe
                    du_lamω'7580''8242'_1708 (coe v14) (coe v3) (coe v15) (coe v16)
                    (coe v11) (coe v12)
                    (coe
                       d_opt_1792 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v15))
                       (coe v16) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v9 v10
        -> coe
             du_iter'8242'_1768 (coe v2) (coe v3) (coe v4) (coe v9) (coe v10)
             (coe
                d_opt_1792 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v9))
      _ -> coe v5
-- Once.LinCore.CoreOpt.Rewrite.optComp
d_optComp_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_optComp_1804 v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_optComp_1804 v0 v1 v3 v4 v5 v6 v7
du_optComp_1804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_optComp_1804 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v3 v5 v6 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v13 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v15 v16 v17 v18
                  -> coe
                       du_relamω_1622 (coe v0) (coe v1) (coe v16) (coe v3) (coe v17)
                       (coe v18) (coe v13) (coe v14) (coe v6)
                       (coe du_known'63'_1234 (coe v2) (coe v3) (coe v6))
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.CoreOpt.Rewrite.optBody
d_optBody_1872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528
d_optBody_1872 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v4 v5 v6 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2542 v13 v14
               -> coe
                    du_pickB_1884 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8)
                    (coe v13) (coe v14)
                    (coe
                       du_gd'63'_884 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v6)
                          (coe v7))
                       (coe v8) (coe v5)
                       (coe
                          d_opt_1792 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v6)
                             (coe v7))
                          (coe v8) (coe v13)))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2554 v13 v14
               -> coe
                    du_pickB_1898 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8)
                    (coe v13) (coe v14)
                    (coe
                       du_gd'63'_884 (coe v6) (coe v7) (coe v8) (coe v5)
                       (coe
                          d_opt_1792 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8) (coe v13)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite._.pickB
d_pickB_1884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528
d_pickB_1884 v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_pickB_1884 v0 v1 v3 v4 v5 v6 v7 v8
du_pickB_1884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528
du_pickB_1884 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2542
             (d_opt_1792
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                   (coe v3))
                (coe v4) (coe v5))
             v8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2542 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite._.pickB
d_pickB_1898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528
d_pickB_1898 v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_pickB_1898 v0 v1 v3 v4 v5 v6 v7 v8
du_pickB_1898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528
du_pickB_1898 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2554
             (d_opt_1792 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
             v8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2554 v5 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.optDefs
d_optDefs_1904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556
d_optDefs_1904 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2558 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2564 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2564
                    (d_optDefs_1904 (coe v0) (coe v7) (coe v5))
                    (d_optBody_1872 (coe v0) (coe v7) (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
