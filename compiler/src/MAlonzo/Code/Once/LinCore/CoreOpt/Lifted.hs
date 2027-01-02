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

module MAlonzo.Code.Once.LinCore.CoreOpt.Lifted where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.AccLoop
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.ExpMap
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Lifted._.Blk
d_Blk_32 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt.Lifted._.Body
d_Body_34 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.Lifted._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.Lifted._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.CoreOpt.Lifted._.Gd
d_Gd_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_52 = erased
-- Once.LinCore.CoreOpt.Lifted._.Kd
d_Kd_62 a0 = ()
-- Once.LinCore.CoreOpt.Lifted._.LTm
d_LTm_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_74 = erased
-- Once.LinCore.CoreOpt.Lifted._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.Lifted._.Sg
d_Sg_98 a0 = ()
-- Once.LinCore.CoreOpt.Lifted._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Lifted._.Sg.cod
d_cod_672 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_672 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_cod_726 (coe v0)
-- Once.LinCore.CoreOpt.Lifted._.Sg.dom
d_dom_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_dom_724 (coe v0)
-- Once.LinCore.CoreOpt.Lifted._.Sg.env
d_env_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_env_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_env_722 (coe v0)
-- Once.LinCore.CoreOpt.Lifted._.Sg.gr
d_gr_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_gr_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_gr_720 (coe v0)
-- Once.LinCore.CoreOpt.Lifted._.Sg.kd
d_kd_680 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_kd_680 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_kd_718 (coe v0)
-- Once.LinCore.CoreOpt.Lifted._.KEnv
d_KEnv_776 a0 a1 a2 a3 = ()
-- Once.LinCore.CoreOpt.Lifted._.WalkV
d_WalkV_778 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.CoreOpt.Lifted._.CompV
d_CompV_832 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.CoreOpt.Lifted._.Ev
d_Ev_854 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.CoreOpt.Lifted.Known
d_Known_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_Known_894 = erased
-- Once.LinCore.CoreOpt.Lifted.wordsKnown
d_wordsKnown_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordsKnown_922 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8
  = du_wordsKnown_922 v4 v7 v8
du_wordsKnown_922 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordsKnown_922 v0 v1 v2
  = if coe v2
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_kω'7580'_1200 v1)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.CoreOpt.Lifted.known⊗
d_known'8855'_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'8855'_940 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_known'8855'_940 v7 v8
du_known'8855'_940 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'8855'_940 v0 v1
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
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_k'8855'_1210
                                                         v5 v10)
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
-- Once.LinCore.CoreOpt.Lifted.knownAfter
d_knownAfter_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_knownAfter_960 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 v7
  = du_knownAfter_960 v4 v6 v7
du_knownAfter_960 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_knownAfter_960 v0 v1 v2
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
-- Once.LinCore.CoreOpt.Lifted.known?
d_known'63'_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_known'63'_978 ~v0 ~v1 ~v2 v3 v4 v5 = du_known'63'_978 v3 v4 v5
du_known'63'_978 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_known'63'_978 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
           -> coe
                du_knownAfter_960 (coe v5)
                (coe du_known'63'_978 (coe v5) (coe v1) (coe v8)) (coe v9)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              du_known'8855'_940
                              (coe du_known'63'_978 (coe v11) (coe v13) (coe v9))
                              (coe du_known'63'_978 (coe v12) (coe v14) (coe v10))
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
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_kω_1190 v9)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846)))
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
                  -> coe
                       du_wordsKnown_922 (coe v0) (coe v9)
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_wordsOnly_1144
                          (coe v0))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Lifted.relamG
d_relamG_1024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_relamG_1024 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9 v10 v11 v12 v13
              v14
  = du_relamG_1024 v5 v6 v9 v10 v11 v12 v13 v14
du_relamG_1024 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_relamG_1024 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v0
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v6 v8) v5
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v2 v3) v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.relamS
d_relamS_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_relamS_1072 v0 v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_relamS_1072 v0 v1 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_relamS_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_relamS_1072 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v12
        -> coe
             du_relamG_1024 (coe v3) (coe v4) (coe v7) (coe v8) (coe v9)
             (coe v10)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.d_kt_1662 (coe v0)
                (coe v1) (coe v3) (coe v5) (coe v6) (coe v12))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134 (coe v3)
                (coe v5) (coe v6) (coe v2)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.d_kt_1662 (coe v0)
                   (coe v1) (coe v3) (coe v5) (coe v6) (coe v12)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v7 v8) v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.relamω
d_relamω_1114 ::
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
d_relamω_1114 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v12
        -> case coe v12 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
               -> case coe v14 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
                      -> coe
                           du_relamS_1072 (coe v0) (coe v1) (coe v4) (coe v13) (coe v5)
                           (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v16)
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.d_sub_1226 (coe v0)
                              (coe v1) (coe v5) (coe v13) (coe v6) (coe v7) (coe v15) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.ExpMap.du_expMap_1164 (coe v0)
             (coe v1) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
             (coe v9) (coe v10)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownOf_2424 (coe v0)
                (coe v1) (coe v5) (coe v6) (coe v7) (coe v8))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.ExpMap.du_mp'63'_954 (coe v5)
                (coe v8)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownOf_2424 (coe v0)
                   (coe v1) (coe v5) (coe v6) (coe v7) (coe v8)))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.d_fd'63'_2294
                (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v5)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_at'45'fuse_928)
                (coe v10)
                (coe MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_here_1140))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.lamωP
d_lamωP_1150 ::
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
d_lamωP_1150 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_lamωP_1150 v7 v8 v9 v10
du_lamωP_1150 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lamωP_1150 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.lamω′
d_lamω'8242'_1180 ::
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
d_lamω'8242'_1180 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'8242'_1180 v3 v4 v5 v6 v7 v8 v9
du_lamω'8242'_1180 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lamω'8242'_1180 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_lamωP_1150 (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134 (coe v1)
         (coe v2) (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt.Lifted.lamωᶜP
d_lamω'7580'P_1206 ::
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
d_lamω'7580'P_1206 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_lamω'7580'P_1206 v7 v8 v9 v10
du_lamω'7580'P_1206 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lamω'7580'P_1206 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.lamωᶜ′
d_lamω'7580''8242'_1236 ::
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
d_lamω'7580''8242'_1236 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lamω'7580''8242'_1236 v3 v4 v5 v6 v7 v8 v9
du_lamω'7580''8242'_1236 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lamω'7580''8242'_1236 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_lamω'7580'P_1206 (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
            (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt.Lifted.lamP
d_lamP_1262 ::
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
d_lamP_1262 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_lamP_1262 v7 v8 v9 v10
du_lamP_1262 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lamP_1262 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.lam′
d_lam'8242'_1292 ::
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
d_lam'8242'_1292 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 v9
  = du_lam'8242'_1292 v3 v4 v5 v6 v7 v8 v9
du_lam'8242'_1292 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_lam'8242'_1292 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_lamP_1262 (coe v4) (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
            (coe v2))
         (coe v3) (coe v0) (coe v6))
-- Once.LinCore.CoreOpt.Lifted.iterP
d_iterP_1314 ::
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
d_iterP_1314 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_iterP_1314 v5 v6 v7 v8
du_iterP_1314 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_iterP_1314 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.iter′
d_iter'8242'_1340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_iter'8242'_1340 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_iter'8242'_1340 v2 v3 v4 v5 v6 v7
du_iter'8242'_1340 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_iter'8242'_1340 v0 v1 v2 v3 v4 v5
  = coe
      du_iterP_1314 (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_blk'63'_918 (coe v0)
         (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
            (coe v1))
         (coe v5))
-- Once.LinCore.CoreOpt.Lifted.opt
d_opt_1356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_opt_1356 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v7 v10 v11
        -> coe
             d_optComp_1368 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
             (coe v4)
             (coe
                d_opt_1356 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4) (coe v10))
             (coe
                d_opt_1356 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7) (coe v11))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (d_opt_1356
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v15) (coe v11))
                           (d_opt_1356
                              (coe v0) (coe v1) (coe v2) (coe v14) (coe v16) (coe v12))
                    _ -> coe v5
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v10 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                    (d_opt_1356
                       (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v10))
                    (d_opt_1356
                       (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12 v13
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v6 v8 v11 v12
             (d_opt_1356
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
                           (d_opt_1356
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
             (d_opt_1356
                (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062
                    (d_opt_1356
                       (coe v0) (coe v1) (coe v11) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
                    (d_opt_1356
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v10 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082
                    (d_opt_1356
                       (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v10))
                    (d_opt_1356
                       (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090
                    (d_opt_1356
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
                    du_lam'8242'_1292 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1356 (coe v0) (coe v1)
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
                    du_lamω'8242'_1180 (coe v14) (coe v3) (coe v15) (coe v16) (coe v11)
                    (coe v12)
                    (coe
                       d_opt_1356 (coe v0) (coe v1) (coe v3) (coe v15) (coe v16)
                       (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v11 v12
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v13 v14 v15 v16
               -> coe
                    du_lamω'7580''8242'_1236 (coe v14) (coe v3) (coe v15) (coe v16)
                    (coe v11) (coe v12)
                    (coe
                       d_opt_1356 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v15))
                       (coe v16) (coe v11))
             _ -> coe v5
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v9 v10
        -> coe
             d_optIt_1412 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
             (coe v10)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_walkV_874 (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v9) (coe v10))
      _ -> coe v5
-- Once.LinCore.CoreOpt.Lifted.optComp
d_optComp_1368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_optComp_1368 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_optV_1382 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.du_compV_1522 (coe v4)
         (coe v5) (coe v6))
-- Once.LinCore.CoreOpt.Lifted.optV
d_optV_1382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.T_CompV_1464 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_optV_1382 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = let v9
          = MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.d_ktC_1618
              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
              (coe v7) (coe v8) in
    coe
      (case coe v8 of
         MAlonzo.Code.Once.LinCore.CoreOpt.KnownTag.C_cv'45'lamω_1482
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v16 v17 v18 v19
                  -> case coe v6 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v25 v26
                         -> coe
                              d_relamω_1114 (coe v0) (coe v1) (coe v2) (coe v3) (coe v17)
                              (coe v4) (coe v18) (coe v19) (coe v25) (coe v26) (coe v7)
                              (coe du_known'63'_978 (coe v3) (coe v4) (coe v7))
                       _ -> coe v9
                _ -> coe v9
         _ -> coe v9)
-- Once.LinCore.CoreOpt.Lifted.optIt
d_optIt_1412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_optIt_1412 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'L_836
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v16 v19 v20
               -> case coe v16 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v21 v22
                      -> case coe v21 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v23 v24
                             -> case coe v22 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v25 v26
                                    -> case coe v26 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v27 v28
                                           -> case coe v27 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v29
                                                  -> case coe v19 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v34 v35
                                                         -> case coe v34 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v37 v40 v41
                                                                -> case coe v41 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v43 v46 v47
                                                                       -> case coe v35 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v49 v52 v53
                                                                              -> case coe v53 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v55 v58 v59
                                                                                     -> case coe
                                                                                               v58 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v65 v66
                                                                                            -> case coe
                                                                                                      v66 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v68 v71 v72
                                                                                                   -> case coe
                                                                                                             v6 of
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v79 v80
                                                                                                          -> coe
                                                                                                               MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_keepL_1082
                                                                                                               (coe
                                                                                                                  v29)
                                                                                                               (coe
                                                                                                                  v23)
                                                                                                               (coe
                                                                                                                  v4)
                                                                                                               (coe
                                                                                                                  v46)
                                                                                                               (coe
                                                                                                                  v71)
                                                                                                               (coe
                                                                                                                  v79)
                                                                                                               (coe
                                                                                                                  v80)
                                                                                                               (coe
                                                                                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_reroundL_1040
                                                                                                                  (coe
                                                                                                                     v2)
                                                                                                                  (coe
                                                                                                                     v29)
                                                                                                                  (coe
                                                                                                                     v23)
                                                                                                                  (coe
                                                                                                                     v4)
                                                                                                                  (coe
                                                                                                                     d_opt_1356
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
                                                                                                                        v46))
                                                                                                                  (coe
                                                                                                                     d_opt_1356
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
                                                                                                                              v27)
                                                                                                                           (coe
                                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                        (coe
                                                                                                                           v23))
                                                                                                                     (coe
                                                                                                                        v23)
                                                                                                                     (coe
                                                                                                                        v71)))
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
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v15 v18 v19
               -> case coe v15 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v20 v21
                      -> case coe v20 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v22 v23
                             -> case coe v18 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v28 v29
                                    -> case coe v28 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v31 v34 v35
                                           -> case coe v35 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v37 v40 v41
                                                  -> case coe v29 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v43 v46 v47
                                                         -> case coe v47 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v49 v52 v53
                                                                -> case coe v52 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v59 v60
                                                                       -> case coe v60 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v62 v65 v66
                                                                              -> case coe v6 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v72 v73
                                                                                     -> coe
                                                                                          MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_keepN_1110
                                                                                          (coe v22)
                                                                                          (coe v4)
                                                                                          (coe v40)
                                                                                          (coe v65)
                                                                                          (coe v72)
                                                                                          (coe v73)
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_reroundN_1058
                                                                                             (coe
                                                                                                v2)
                                                                                             (coe
                                                                                                v22)
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                d_opt_1356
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
                                                                                                      v22))
                                                                                                (coe
                                                                                                   v4)
                                                                                                (coe
                                                                                                   v40))
                                                                                             (coe
                                                                                                d_opt_1356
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
                                                                                                      v22))
                                                                                                (coe
                                                                                                   v22)
                                                                                                (coe
                                                                                                   v65)))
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
             du_iter'8242'_1340 (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
             (coe
                d_opt_1356 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.RootV
d_RootV_1494 a0 a1 a2 a3 a4 a5 = ()
data T_RootV_1494
  = C_rv'45''8728'_1510 | C_rv'45'case_1522 | C_rv'45'other_1530
-- Once.LinCore.CoreOpt.Lifted.rootV
d_rootV_1542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RootV_1494
d_rootV_1542 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_rootV_1542 v3 v5
du_rootV_1542 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_RootV_1494
du_rootV_1542 v0 v1
  = let v2 = coe C_rv'45'other_1530 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4 v7 v8
           -> coe C_rv'45''8728'_1510
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v9 v10
                  -> coe C_rv'45'case_1522
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.CoreOpt.Lifted.root
d_root_1562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_root_1562 v0 v1 v2 v3 v4 v5
  = coe
      d_rootBy_1574 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe du_rootV_1542 (coe v3) (coe v5))
-- Once.LinCore.CoreOpt.Lifted.rootBy
d_rootBy_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_RootV_1494 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_rootBy_1574 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C_rv'45''8728'_1510
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v13 v16 v17
               -> coe
                    d_rootC_1590 (coe v0) (coe v1) (coe v2) (coe v3) (coe v13) (coe v4)
                    (coe v16) (coe v17)
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.AccLoop.du_accAt_3418 (coe v0)
                       (coe v1) (coe v2) (coe v3) (coe v13) (coe v4)
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_at'45'tail_926)
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_lv'45'id_2308)
                       (coe v16) (coe v17))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rv'45'case_1522
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v12 v13
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v18 v19
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958
                           (d_root_1562
                              (coe v0) (coe v1) (coe v2) (coe v12) (coe v4) (coe v18))
                           (d_root_1562
                              (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v19))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rv'45'other_1530 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.rootC
d_rootC_1590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.T_Ev_2342 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_rootC_1590 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.du_betaE_2418
             (coe v3) (coe v4) (coe v5)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.KnownClosure.C_lv'45'id_2308)
             (coe v6) (coe v7) (coe v9)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (d_root_1562 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.optR
d_optR_1622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_optR_1622 v0 v1 v2 v3 v4 v5
  = coe
      d_root_1562 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         d_opt_1356 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
-- Once.LinCore.CoreOpt.Lifted.body1P
d_body1P_1640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
d_body1P_1640 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9
  = du_body1P_1640 v6 v7 v8 v9
du_body1P_1640 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
du_body1P_1640 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.bodyωP
d_bodyωP_1670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
d_bodyωP_1670 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9
  = du_bodyωP_1670 v6 v7 v8 v9
du_bodyωP_1670 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
du_bodyωP_1670 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v2 v4
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v0 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.optBody
d_optBody_1690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
d_optBody_1690 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v4 v5 v6 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v13 v14
               -> coe
                    du_body1P_1640 (coe v13) (coe v14)
                    (coe
                       d_optR_1622 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v6)
                          (coe v7))
                       (coe v8) (coe v13))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v6)
                          (coe v7))
                       (coe v8) (coe v5)
                       (coe
                          d_optR_1622 (coe v0) (coe v1)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v6)
                             (coe v7))
                          (coe v8) (coe v13)))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v13 v14
               -> coe
                    du_bodyωP_1670 (coe v13) (coe v14)
                    (coe
                       d_optR_1622 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8) (coe v13))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_gd'63'_1134 (coe v6)
                       (coe v7) (coe v8) (coe v5)
                       (coe
                          d_optR_1622 (coe v0) (coe v1) (coe v6) (coe v7) (coe v8)
                          (coe v13)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted.optDefs
d_optDefs_1706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
d_optDefs_1706 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572 -> coe v2
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578
                    (d_optDefs_1706 (coe v0) (coe v7) (coe v5))
                    (d_optBody_1690 (coe v0) (coe v7) (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Lifted._.At
d_At_1999 a0 = ()
-- Once.LinCore.CoreOpt.Lifted._.Pos
d_Pos_2001 a0 a1 a2 = ()
-- Once.LinCore.CoreOpt.Lifted._.Lv
d_Lv_2003 a0 a1 a2 = ()
