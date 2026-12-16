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
-- Once.LinCore.CoreOpt.Rewrite._.Cx
d_Cx_42 a0 = ()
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
d_info_684 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_684 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Rewrite._.Sig.sA
d_sA_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Rewrite._.Sig.sB
d_sB_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Rewrite.m2
d_m2_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_m2_780 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_m2_780 v4 v5 v6
du_m2_780 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_m2_780 v0 v1 v2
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
d_m1_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> () -> (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> Maybe AgdaAny
d_m1_798 ~v0 ~v1 ~v2 v3 v4 = du_m1_798 v3 v4
du_m1_798 :: (AgdaAny -> AgdaAny) -> Maybe AgdaAny -> Maybe AgdaAny
du_m1_798 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.WalkV
d_WalkV_816 a0 a1 a2 a3 a4 a5 a6 = ()
data T_WalkV_816 = C_wv'45'L_836 | C_wv'45'N_850 | C_wv'45'no_860
-- Once.LinCore.CoreOpt.Rewrite.walkV
d_walkV_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 -> T_WalkV_816
d_walkV_874 ~v0 ~v1 ~v2 v3 v4 v5 v6 = du_walkV_874 v3 v4 v5 v6
du_walkV_874 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 -> T_WalkV_816
du_walkV_874 v0 v1 v2 v3
  = let v4 = coe C_wv'45'no_860 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v11 v12
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                  -> case coe v13 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v15
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v16 v17
                                -> case coe v17 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v18 v19
                                       -> case coe v18 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v20
                                              -> case coe v1 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v21 v22
                                                     -> case coe v22 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v23 v24
                                                            -> case coe v23 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v25
                                                                   -> case coe v25 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v26 v27
                                                                          -> case coe v27 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v28 v29
                                                                                 -> case coe v28 of
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v30
                                                                                        -> case coe
                                                                                                  v2 of
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v32 v35 v36
                                                                                               -> case coe
                                                                                                         v32 of
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v37 v38
                                                                                                      -> case coe
                                                                                                                v37 of
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v39 v40
                                                                                                             -> case coe
                                                                                                                       v38 of
                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v41 v42
                                                                                                                    -> case coe
                                                                                                                              v42 of
                                                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v43 v44
                                                                                                                           -> case coe
                                                                                                                                     v43 of
                                                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v45
                                                                                                                                  -> case coe
                                                                                                                                            v35 of
                                                                                                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v50 v51
                                                                                                                                         -> case coe
                                                                                                                                                   v50 of
                                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v53 v56 v57
                                                                                                                                                -> case coe
                                                                                                                                                          v57 of
                                                                                                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v59 v62 v63
                                                                                                                                                       -> case coe
                                                                                                                                                                 v51 of
                                                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v65 v68 v69
                                                                                                                                                              -> case coe
                                                                                                                                                                        v69 of
                                                                                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v71 v74 v75
                                                                                                                                                                     -> case coe
                                                                                                                                                                               v74 of
                                                                                                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v81 v82
                                                                                                                                                                            -> case coe
                                                                                                                                                                                      v82 of
                                                                                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v84 v87 v88
                                                                                                                                                                                   -> coe
                                                                                                                                                                                        C_wv'45'L_836
                                                                                                                                                                                 _ -> coe
                                                                                                                                                                                        v4
                                                                                                                                                                          _ -> coe
                                                                                                                                                                                 v4
                                                                                                                                                                   _ -> coe
                                                                                                                                                                          v4
                                                                                                                                                            _ -> coe
                                                                                                                                                                   v4
                                                                                                                                                     _ -> coe
                                                                                                                                                            v4
                                                                                                                                              _ -> coe
                                                                                                                                                     v4
                                                                                                                                       _ -> coe
                                                                                                                                              v4
                                                                                                                                _ -> coe
                                                                                                                                       v4
                                                                                                                         _ -> coe
                                                                                                                                v4
                                                                                                                  _ -> coe
                                                                                                                         v4
                                                                                                           _ -> coe
                                                                                                                  v4
                                                                                                    _ -> coe
                                                                                                           v4
                                                                                             _ -> coe
                                                                                                    v4
                                                                                      _ -> coe v4
                                                                               _ -> coe v4
                                                                        _ -> coe v4
                                                                 _ -> coe v4
                                                          _ -> coe v4
                                                   _ -> coe v4
                                            _ -> coe v4
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v10 v11
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                                -> case coe v2 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
                                       -> case coe v19 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v24 v25
                                              -> case coe v24 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v26 v27
                                                     -> case coe v22 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v32 v33
                                                            -> case coe v32 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v35 v38 v39
                                                                   -> case coe v39 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v41 v44 v45
                                                                          -> case coe v33 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v47 v50 v51
                                                                                 -> case coe v51 of
                                                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v53 v56 v57
                                                                                        -> case coe
                                                                                                  v56 of
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v63 v64
                                                                                               -> case coe
                                                                                                         v64 of
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v66 v69 v70
                                                                                                      -> coe
                                                                                                           C_wv'45'N_850
                                                                                                    _ -> coe
                                                                                                           v4
                                                                                             _ -> coe
                                                                                                    v4
                                                                                      _ -> coe v4
                                                                               _ -> coe v4
                                                                        _ -> coe v4
                                                                 _ -> coe v4
                                                          _ -> coe v4
                                                   _ -> coe v4
                                            _ -> coe v4
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.Rewrite.walkB
d_walkB_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  T_WalkV_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_walkB_898 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_walkB_898 v7
du_walkB_898 ::
  T_WalkV_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_walkB_898 v0
  = case coe v0 of
      C_wv'45'L_836
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'walkL_1652)
      C_wv'45'N_850
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'walkN_1668)
      C_wv'45'no_860 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.blk?
d_blk'63'_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_blk'63'_918 ~v0 ~v1 v2 v3 v4 v5 = du_blk'63'_918 v2 v3 v4 v5
du_blk'63'_918 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_blk'63'_918 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
        -> coe
             du_m2_780
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234)
             (coe du_blk'63'_918 (coe v0) (coe v5) (coe v2) (coe v8))
             (coe du_blk'63'_918 (coe v0) (coe v1) (coe v5) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                      -> coe
                           du_m2_780
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250)
                           (coe du_blk'63'_918 (coe v0) (coe v11) (coe v13) (coe v9))
                           (coe du_blk'63'_918 (coe v0) (coe v12) (coe v14) (coe v10))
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
                    du_m2_780
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344)
                    (coe du_blk'63'_918 (coe v0) (coe v10) (coe v2) (coe v8))
                    (coe du_blk'63'_918 (coe v0) (coe v11) (coe v2) (coe v9))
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
             du_m1_798
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'cata_1390)
             (coe
                du_blk'63'_918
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
                           du_m1_798
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lend_1436)
                           (coe
                              du_blk'63'_918
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v9))
                              (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
        -> coe
             du_m1_798
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446)
             (coe
                du_blk'63'_918
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                (coe v2) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> coe
                    du_m1_798
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'fst_1458)
                    (coe du_blk'63'_918 (coe v9) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> coe
                    du_m1_798
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470)
                    (coe du_blk'63'_918 (coe v10) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
               -> coe
                    du_m2_780
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'caseE_1484)
                    (coe du_blk'63'_918 (coe v10) (coe v1) (coe v2) (coe v8))
                    (coe du_blk'63'_918 (coe v11) (coe v1) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v8
               -> coe
                    du_m1_798
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bout_1494)
                    (coe
                       du_blk'63'_918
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
        -> coe
             du_walkB_898
             (coe
                du_walkV_874 (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                   (coe v1))
                (coe v7) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.evL
d_evL_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_evL_998 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_evL_998 v3 v4 v5 v6 v7 v8 v9
du_evL_998 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_evL_998 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v2
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe v1))
                                   v3 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                   (coe v1))
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe v1)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                               (coe v0))
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                            (coe v1))
                                         v4
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe v1)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe v1)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                              (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                                    (coe v0))
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                   (coe v1))
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v7 v8))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.evN
d_evN_1018 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_evN_1018 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_evN_1018 v3 v4 v5 v6 v7 v8
du_evN_1018 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_evN_1018 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe v0))
                                   v2 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                   (coe v0))
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe v0)
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                            (coe v0))
                                         v3
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe v0)
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                            (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                                   (coe v0))
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v6 v7))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.reroundL
d_reroundL_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_reroundL_1040 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_reroundL_1040 v2 v3 v4 v5 v6 v7
du_reroundL_1040 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_reroundL_1040 v0 v1 v2 v3 v4 v5
  = coe
      du_evL_998 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         du_blk'63'_918 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v2))
         (coe v3) (coe v4))
      (coe
         du_blk'63'_918 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v1))
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
            (coe v2))
         (coe v2) (coe v5))
-- Once.LinCore.CoreOpt.Rewrite.reroundN
d_reroundN_1058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_reroundN_1058 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_reroundN_1058 v2 v3 v4 v5 v6
du_reroundN_1058 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_reroundN_1058 v0 v1 v2 v3 v4
  = coe
      du_evN_1018 (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         du_blk'63'_918 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
         (coe v2) (coe v3))
      (coe
         du_blk'63'_918 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
         (coe v1) (coe v4))
-- Once.LinCore.CoreOpt.Rewrite.keepL
d_keepL_1082 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_keepL_1082 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9 v10
  = du_keepL_1082 v3 v4 v5 v6 v7 v8 v9 v10
du_keepL_1082 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_keepL_1082 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8 -> coe v8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 (coe v0))
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v2
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
                         v3 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 (coe v0))
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                         (coe v1))
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 (coe v0))
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))))
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                  (coe v1))
                               v4 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                              (coe v0))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                    (coe v0))
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                                          (coe v0))
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 (coe v0))
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v0))
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
                                              (coe v0))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))))
                         (coe v1))
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v5 v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.keepN
d_keepN_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_keepN_1110 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_keepN_1110 v3 v4 v5 v6 v7 v8 v9
du_keepN_1110 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_keepN_1110 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7 -> coe v7
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v0))
                         v2 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                         (coe v0))
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)))
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v0))
                               v3 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)))
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892)))))))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))))))
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974)
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)))))
                         (coe v0))
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920)
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986)
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v4 v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.gd?
d_gd'63'_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe AgdaAny
d_gd'63'_1134 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_gd'63'_1134 v2 v3 v4 v5 v6
du_gd'63'_1134 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe AgdaAny
du_gd'63'_1134 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe du_blk'63'_918 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.wordsOnly
d_wordsOnly_1144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_wordsOnly_1144 ~v0 v1 = du_wordsOnly_1144 v1
du_wordsOnly_1144 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_wordsOnly_1144 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_wordsOnly_1144 (coe v1)) (coe du_wordsOnly_1144 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_wordsOnly_1144 (coe v1)) (coe du_wordsOnly_1144 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v1 v2
        -> coe du_wordsOnly_1144 (coe v2)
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
d_KEnv_1174 a0 a1 a2 a3 = ()
data T_KEnv_1174
  = C_kid_1180 |
    C_kω_1190 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_kω'7580'_1200 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 |
    C_k'8855'_1210 T_KEnv_1174 T_KEnv_1174 | C_kno_1214
-- Once.LinCore.CoreOpt.Rewrite.sub
d_sub_1226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_sub_1226 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v7) (coe v6)
-- Once.LinCore.CoreOpt.Rewrite.go
d_go_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_KEnv_1174 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_go_1238 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v9 v12 v13
        -> coe
             du_m2_780
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v9)
             (coe
                d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v9) (coe v5)
                (coe v12) (coe v7))
             (coe
                d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                (coe v13) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v13 v14
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                      -> coe
                           du_m2_780
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868)
                           (coe
                              d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15) (coe v17)
                              (coe v13) (coe v7))
                           (coe
                              d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v16) (coe v18)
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
                    du_m2_780 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958)
                    (coe
                       d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v14) (coe v5)
                       (coe v12) (coe v7))
                    (coe
                       d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15) (coe v5)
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
                    du_m1_798
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v8 v3 v13 v14)
                    (coe
                       d_go_1238 (coe v0) (coe v1)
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
                    du_onlyId_1306 (coe v7)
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
                           du_m1_798 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044)
                           (coe
                              d_go_1238 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                                 (coe v13))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                                 (coe v13))
                              (coe v14) (coe v16) (coe v12)
                              (coe C_k'8855'_1210 v7 (coe C_kid_1180)))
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
                    du_subFst_1280 (coe v0) (coe v1) (coe v13) (coe v4) (coe v5)
                    (coe v3) (coe v7) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> coe
                    du_subSnd_1294 (coe v0) (coe v1) (coe v14) (coe v4) (coe v5)
                    (coe v3) (coe v7) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v12 v13
        -> coe
             du_onlyId_1306 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v12 v13)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v11
        -> coe
             du_onlyId_1306 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v11)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
        -> coe
             du_onlyId_1306 (coe v7)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v9 v13
        -> coe
             du_onlyId_1306 (coe v7)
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
        -> coe du_subBev_1266 (coe v4) (coe v3) (coe v7)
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
             du_goIt_1254 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v11)
             (coe
                du_walkV_874 (coe v4)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v5)
                   (coe v4))
                (coe v11) (coe v12))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.goIt
d_goIt_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  T_WalkV_816 ->
  T_KEnv_1174 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_goIt_1254 v0 v1 v2 v3 v4 v5 v6 ~v7 v8 v9
  = du_goIt_1254 v0 v1 v2 v3 v4 v5 v6 v8 v9
du_goIt_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_WalkV_816 ->
  T_KEnv_1174 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_goIt_1254 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v7 of
      C_wv'45'L_836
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
                                                                                                   -> coe
                                                                                                        MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                                                        (coe
                                                                                                           d_go_1238
                                                                                                           (coe
                                                                                                              v0)
                                                                                                           (coe
                                                                                                              v1)
                                                                                                           (coe
                                                                                                              v2)
                                                                                                           (coe
                                                                                                              v3)
                                                                                                           (coe
                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                              (coe
                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                              (coe
                                                                                                                 v24))
                                                                                                           (coe
                                                                                                              v5)
                                                                                                           (coe
                                                                                                              v47)
                                                                                                           (coe
                                                                                                              v8))
                                                                                                        (coe
                                                                                                           (\ v74 ->
                                                                                                              coe
                                                                                                                MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                                                                (coe
                                                                                                                   d_go_1238
                                                                                                                   (coe
                                                                                                                      v0)
                                                                                                                   (coe
                                                                                                                      v1)
                                                                                                                   (coe
                                                                                                                      v2)
                                                                                                                   (coe
                                                                                                                      v3)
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
                                                                                                                      v72)
                                                                                                                   (coe
                                                                                                                      v8))
                                                                                                                (coe
                                                                                                                   du_reroundL_1040
                                                                                                                   (coe
                                                                                                                      v3)
                                                                                                                   (coe
                                                                                                                      v30)
                                                                                                                   (coe
                                                                                                                      v24)
                                                                                                                   (coe
                                                                                                                      v5)
                                                                                                                   (coe
                                                                                                                      v74))))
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
      C_wv'45'N_850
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
                                                                              -> coe
                                                                                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                                   (coe
                                                                                      d_go_1238
                                                                                      (coe v0)
                                                                                      (coe v1)
                                                                                      (coe v2)
                                                                                      (coe v3)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                         (coe v23))
                                                                                      (coe v5)
                                                                                      (coe v41)
                                                                                      (coe v8))
                                                                                   (coe
                                                                                      (\ v68 ->
                                                                                         coe
                                                                                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                                                                           (coe
                                                                                              d_go_1238
                                                                                              (coe
                                                                                                 v0)
                                                                                              (coe
                                                                                                 v1)
                                                                                              (coe
                                                                                                 v2)
                                                                                              (coe
                                                                                                 v3)
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                 (coe
                                                                                                    v23))
                                                                                              (coe
                                                                                                 v23)
                                                                                              (coe
                                                                                                 v66)
                                                                                              (coe
                                                                                                 v8))
                                                                                           (coe
                                                                                              du_reroundN_1058
                                                                                              (coe
                                                                                                 v3)
                                                                                              (coe
                                                                                                 v23)
                                                                                              (coe
                                                                                                 v5)
                                                                                              (coe
                                                                                                 v68))))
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
      C_wv'45'no_860
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe
                d_go_1238 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v5)
                   (coe v4))
                (coe v6) (coe v8))
             (coe
                (\ v13 ->
                   coe
                     du_m1_798
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v13)
                     (coe
                        du_blk'63'_918 (coe v3) (coe v4)
                        (coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v5)
                           (coe v4))
                        (coe v13))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.subBev
d_subBev_1266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_subBev_1266 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 = du_subBev_1266 v3 v5 v6
du_subBev_1266 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 -> Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_subBev_1266 v0 v1 v2
  = case coe v2 of
      C_kid_1180
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152)
      C_kω_1190 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
      C_kω'7580'_1200 v7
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
      C_kno_1214 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.subFst
d_subFst_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_subFst_1280 v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_subFst_1280 v0 v1 v2 v4 v5 v6 v7 v8
du_subFst_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_subFst_1280 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_kid_1180
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v7)
      C_k'8855'_1210 v12 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> coe
                    du_m1_798 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062)
                    (coe
                       d_go_1238 (coe v0) (coe v1) (coe v2) (coe v14) (coe v3) (coe v4)
                       (coe v7) (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_kno_1214 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.subSnd
d_subSnd_1294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_subSnd_1294 v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_subSnd_1294 v0 v1 v3 v4 v5 v6 v7 v8
du_subSnd_1294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_subSnd_1294 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      C_kid_1180
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v7)
      C_k'8855'_1210 v12 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> coe
                    du_m1_798 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072)
                    (coe
                       d_go_1238 (coe v0) (coe v1) (coe v2) (coe v15) (coe v3) (coe v4)
                       (coe v7) (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_kno_1214 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Rewrite.onlyId
d_onlyId_1306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_KEnv_1174 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_onlyId_1306 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_onlyId_1306 v6 v7
du_onlyId_1306 ::
  T_KEnv_1174 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_onlyId_1306 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         C_kid_1180
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Rewrite.isAddSem
d_isAddSem_1534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isAddSem_1534 ~v0 ~v1 ~v2 v3 = du_isAddSem_1534 v3
du_isAddSem_1534 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isAddSem_1534 v0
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
d_isAdd_1536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isAdd_1536 ~v0 v1 = du_isAdd_1536 v1
du_isAdd_1536 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isAdd_1536 v0
  = coe
      du_isAddSem_1534
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.CoreOpt.Rewrite.isMulSem
d_isMulSem_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isMulSem_1544 ~v0 ~v1 ~v2 v3 = du_isMulSem_1544 v3
du_isMulSem_1544 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isMulSem_1544 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> case coe v4 of
                       MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32 v8 v9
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
-- Once.LinCore.CoreOpt.Rewrite.isMul
d_isMul_1546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isMul_1546 ~v0 v1 = du_isMul_1546 v1
du_isMul_1546 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isMul_1546 v0
  = coe
      du_isMulSem_1544
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_sem_118
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
