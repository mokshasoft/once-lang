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

module MAlonzo.Code.Once.LinCore.CoreOptL where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.CoreOpt
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOptL._.Blk
d_Blk_30 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOptL._.Body
d_Body_32 a0 a1 a2 = ()
-- Once.LinCore.CoreOptL._.Cx
d_Cx_40 a0 = ()
-- Once.LinCore.CoreOptL._.Defs
d_Defs_42 a0 a1 = ()
-- Once.LinCore.CoreOptL._.Gd
d_Gd_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 -> ()
d_Gd_50 = erased
-- Once.LinCore.CoreOptL._.Kd
d_Kd_60 a0 = ()
-- Once.LinCore.CoreOptL._.LTm
d_LTm_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> ()
d_LTm_72 = erased
-- Once.LinCore.CoreOptL._.LTy
d_LTy_74 a0 = ()
-- Once.LinCore.CoreOptL._.Sg
d_Sg_96 a0 = ()
-- Once.LinCore.CoreOptL._.Tm
d_Tm_104 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOptL._.Sg.cod
d_cod_660 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_cod_660 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_cod_724 (coe v0)
-- Once.LinCore.CoreOptL._.Sg.dom
d_dom_662 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_dom_662 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_dom_722 (coe v0)
-- Once.LinCore.CoreOptL._.Sg.env
d_env_664 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_env_664 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_env_720 (coe v0)
-- Once.LinCore.CoreOptL._.Sg.gr
d_gr_666 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156
d_gr_666 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_gr_718 (coe v0)
-- Once.LinCore.CoreOptL._.Sg.kd
d_kd_668 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Kd_150
d_kd_668 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_kd_716 (coe v0)
-- Once.LinCore.CoreOptL._.KEnv
d_KEnv_764 a0 a1 a2 a3 = ()
-- Once.LinCore.CoreOptL.Known
d_Known_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> ()
d_Known_798 = erased
-- Once.LinCore.CoreOptL.wordsKnown
d_wordsKnown_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordsKnown_826 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8
  = du_wordsKnown_826 v4 v7 v8
du_wordsKnown_826 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordsKnown_826 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Once.LinCore.CoreOpt.C_kω'7580'_948 v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.C_lid_844)))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOptL.known⊗
d_known'8855'_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'8855'_844 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_known'8855'_844 v7 v8
du_known'8855'_844 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'8855'_844 v0 v1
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
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.CoreOpt.C_k'8855'_958
                                                         v5 v10)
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
-- Once.LinCore.CoreOptL.knownAfter
d_knownAfter_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_knownAfter_864 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_knownAfter_864 v4 v6 v7
du_knownAfter_864 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_knownAfter_864 v0 v1 v2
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
-- Once.LinCore.CoreOptL.known?
d_known'63'_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'63'_882 ~v0 ~v1 ~v2 v3 v4 v5 = du_known'63'_882 v3 v4 v5
du_known'63'_882 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'63'_882 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v5 v8 v9
           -> coe
                du_knownAfter_864 (coe v5)
                (coe du_known'63'_882 (coe v5) (coe v1) (coe v8)) (coe v9)
         MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
                         -> coe
                              du_known'8855'_844
                              (coe du_known'63'_882 (coe v11) (coe v13) (coe v9))
                              (coe du_known'63'_882 (coe v12) (coe v14) (coe v10))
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
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe MAlonzo.Code.Once.LinCore.CoreOpt.C_kω_938 v9)
                             (coe MAlonzo.Code.Once.LinCore.Core.C_lid_844)))
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v11 v12 v13 v14
                  -> coe
                       du_wordsKnown_826 (coe v0) (coe v9)
                       (coe MAlonzo.Code.Once.LinCore.CoreOpt.du_wordsOnly_892 (coe v0))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOptL.relamG
d_relamG_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_relamG_928 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9 v10 v11 v12 v13
             v14
  = du_relamG_928 v5 v6 v9 v10 v11 v12 v13 v14
du_relamG_928 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_relamG_928 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v0
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v6 v8) v5
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v1
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v2 v3) v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.relamS
d_relamS_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_relamS_976 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_relamS_976 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_relamS_976 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_relamS_976 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             du_relamG_928 (coe v1) (coe v2) (coe v5) (coe v6) (coe v7) (coe v8)
             (coe v10)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.du_gd'63'_882 (coe v1) (coe v3)
                (coe v4) (coe v0) (coe v10))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v2
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v5 v6) v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.relamω
d_relamω_1018 ::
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
d_relamω_1018 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11
  = du_relamω_1018 v0 v1 v4 v5 v6 v7 v8 v9 v10 v11
du_relamω_1018 ::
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
du_relamω_1018 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
               -> case coe v12 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                      -> coe
                           du_relamS_976 (coe v2) (coe v11) (coe v3) (coe v4) (coe v5)
                           (coe v6) (coe v7) (coe v8) (coe v14)
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.d_sub_970 (coe v0) (coe v1)
                              (coe v3) (coe v11) (coe v4) (coe v5) (coe v13) (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v3
             (coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v6 v7) v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.lamωP
d_lamωP_1054 ::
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
d_lamωP_1054 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_lamωP_1054 v7 v8 v9 v10
du_lamωP_1054 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lamωP_1054 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.lamω′
d_lamω'8242'_1084 ::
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
d_lamω'8242'_1084 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'8242'_1084 v3 v4 v5 v6 v7 v8 v9
du_lamω'8242'_1084 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lamω'8242'_1084 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_lamωP_1054 (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.du_gd'63'_882 (coe v1) (coe v2)
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOptL.lamωᶜP
d_lamω'7580'P_1110 ::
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
d_lamω'7580'P_1110 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_lamω'7580'P_1110 v7 v8 v9 v10
du_lamω'7580'P_1110 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lamω'7580'P_1110 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.lamωᶜ′
d_lamω'7580''8242'_1140 ::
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
d_lamω'7580''8242'_1140 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'7580''8242'_1140 v3 v4 v5 v6 v7 v8 v9
du_lamω'7580''8242'_1140 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lamω'7580''8242'_1140 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_lamω'7580'P_1110 (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.du_gd'63'_882
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOptL.lamP
d_lamP_1166 ::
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
d_lamP_1166 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_lamP_1166 v7 v8 v9 v10
du_lamP_1166 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lamP_1166 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.lam′
d_lam'8242'_1196 ::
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
d_lam'8242'_1196 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lam'8242'_1196 v3 v4 v5 v6 v7 v8 v9
du_lam'8242'_1196 ::
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_lam'8242'_1196 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_lamP_1166 (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.du_gd'63'_882
         (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOptL.iterP
d_iterP_1218 ::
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
d_iterP_1218 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_iterP_1218 v5 v6 v7 v8
du_iterP_1218 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_iterP_1218 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.iter′
d_iter'8242'_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_iter'8242'_1244 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_iter'8242'_1244 v2 v3 v4 v5 v6 v7
du_iter'8242'_1244 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Blk_826 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_iter'8242'_1244 v0 v1 v2 v3 v4 v5
  = coe
      du_iterP_1218 (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.du_blk'63'_804 (coe v0) (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v2) (coe v1))
         (coe v5))
-- Once.LinCore.CoreOptL.opt
d_opt_1260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_opt_1260 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v7 v10 v11
        -> coe
             du_optComp_1272 (coe v0) (coe v1) (coe v3) (coe v7) (coe v4)
             (coe
                d_opt_1260 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_opt_1260 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866
                           (d_opt_1260
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_opt_1260
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_lcase_956 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_lcase_956
                    (d_opt_1260
                       (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_opt_1260
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v6 v8 v11 v12
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v6 v8 v11
             (d_opt_1260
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
                           (d_opt_1260
                              (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v2) (coe v11))
                              (coe v12) (coe v14) (coe v10))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v9
        -> coe
             MAlonzo.Code.Once.LinCore.Core.C_blift_1048
             (d_opt_1260
                (coe v0) (coe v1) (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                (coe v3) (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.C_bfst_1058 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bfst_1058
                    (d_opt_1260
                       (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068
                    (d_opt_1260
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078
                    (d_opt_1260
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_opt_1260
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_bout_1086 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C_μt_194 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C_bout_1086
                    (d_opt_1260
                       (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v10) (coe v2))
                       (coe v3) (coe v4) (coe v9))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v13 v14 v15 v16
               -> coe
                    du_lam'8242'_1196 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1260 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v3) (coe v15))
                       (coe v16) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v13 v14 v15 v16
               -> coe
                    du_lamω'8242'_1084 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1260 (coe v0) (coe v1) (coe v3) (coe v15) (coe v16)
                       (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v13 v14 v15 v16
               -> coe
                    du_lamω'7580''8242'_1140 (coe v14) (coe v3) (coe v15) (coe v16)
                    (coe v11) (coe v12)
                    (coe
                       d_opt_1260 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v3) (coe v15))
                       (coe v16) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v9 v10
        -> coe
             du_iter'8242'_1244 (coe v2) (coe v3) (coe v4) (coe v9) (coe v10)
             (coe
                d_opt_1260 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v4) (coe v3))
                (coe v9))
      _ -> coe v5
-- Once.LinCore.CoreOptL.optComp
d_optComp_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
d_optComp_1272 v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_optComp_1272 v0 v1 v3 v4 v5 v6 v7
du_optComp_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816
du_optComp_1272 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v3 v5 v6 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v13 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v15 v16 v17 v18
                  -> coe
                       du_relamω_1018 (coe v0) (coe v1) (coe v16) (coe v3) (coe v17)
                       (coe v18) (coe v13) (coe v14) (coe v6)
                       (coe du_known'63'_882 (coe v2) (coe v3) (coe v6))
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.CoreOptL.body1P
d_body1P_1348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
d_body1P_1348 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9
  = du_body1P_1348 v6 v7 v8 v9
du_body1P_1348 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
du_body1P_1348 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_b1_2536 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_b1_2536 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.bodyωP
d_bodyωP_1378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
d_bodyωP_1378 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9
  = du_bodyωP_1378 v6 v7 v8 v9
du_bodyωP_1378 ::
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.T_Body_2522
du_bodyωP_1378 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.C_bω_2548 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.C_bω_2548 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.optBody
d_optBody_1398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Body_2522 ->
  MAlonzo.Code.Once.LinCore.Core.T_Body_2522
d_optBody_1398 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.C_sg_726 v4 v5 v6 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.C_b1_2536 v13 v14
               -> coe
                    du_body1P_1348 (coe v13) (coe v14)
                    (coe
                       d_opt_1260 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v6) (coe v7))
                       (coe v8) (coe v13))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.du_gd'63'_882
                       (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v6) (coe v7))
                       (coe v8) (coe v5)
                       (coe
                          d_opt_1260 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v6) (coe v7))
                          (coe v8) (coe v13)))
             MAlonzo.Code.Once.LinCore.Core.C_bω_2548 v13 v14
               -> coe
                    du_bodyωP_1378 (coe v13) (coe v14)
                    (coe
                       d_opt_1260 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8) (coe v13))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.du_gd'63'_882 (coe v6) (coe v7)
                       (coe v8) (coe v5)
                       (coe
                          d_opt_1260 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8) (coe v13)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOptL.optDefs
d_optDefs_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550
d_optDefs_1414 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.C_ε_2552 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.C__'9656'__2558 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'9656'__732 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.C__'9656'__2558
                    (d_optDefs_1414 (coe v0) (coe v7) (coe v5))
                    (d_optBody_1398 (coe v0) (coe v7) (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
