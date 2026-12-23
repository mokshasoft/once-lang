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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Walk.Read where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Arm.Walk.Read._.Kd
d_Kd_1 a0 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.Defs
d_Defs_18 a0 a1 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.LTy
d_LTy_22 a0 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.Tm
d_Tm_24 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.SV
d_SV_140 a0 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.envOf
d_envOf_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_envOf_142 ~v0 = du_envOf_142
du_envOf_142 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_envOf_142
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
-- Once.LinCore.VCode.Arm.Walk.Read._.normal
d_normal_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_normal_144 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.pureSig
d_pureSig_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureSig_146 ~v0 = du_pureSig_146
du_pureSig_146 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureSig_146
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_pureSig_880
-- Once.LinCore.VCode.Arm.Walk.Read._.Accum
d_Accum_212 a0 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.Calls
d_Calls_216 a0 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.Step
d_Step_218 a0 = ()
-- Once.LinCore.VCode.Arm.Walk.Read._.accum?
d_accum'63'_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
d_accum'63'_222 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_accum'63'_1194
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.callL
d_callL_224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_callL_224 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.callSV
d_callSV_226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_callSV_226 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.calls
d_calls_228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Calls_880
d_calls_228 ~v0 = du_calls_228
du_calls_228 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Calls_880
du_calls_228
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.du_calls_940
-- Once.LinCore.VCode.Arm.Walk.Read._.readNode
d_readNode_236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
d_readNode_236 ~v0 = du_readNode_236
du_readNode_236 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864
du_readNode_236
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.du_readNode_1058
-- Once.LinCore.VCode.Arm.Walk.Read._.stepOf
d_stepOf_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856
d_stepOf_238 ~v0 = du_stepOf_238
du_stepOf_238 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856
du_stepOf_238
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.du_stepOf_1032
-- Once.LinCore.VCode.Arm.Walk.Read._.wordy
d_wordy_242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_wordy_242 ~v0 = du_wordy_242
du_wordy_242 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_wordy_242
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.du_wordy_990
-- Once.LinCore.VCode.Arm.Walk.Read._.Accum.between
d_between_246 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Step_856
d_between_246 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_between_876
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.Accum.first
d_first_248 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_first_248 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_first_872
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.Accum.second
d_second_250 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.T_Accum_864 ->
  Integer
d_second_250 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_second_874
      (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.LIST
d_LIST_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_270 ~v0 = du_LIST_270
du_LIST_270 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_270
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead
d_ListRead_286 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_ListRead_286
  = C_constructor_350 MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.fz
d_fz_326 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fz_326 v0
  = case coe v0 of
      C_constructor_350 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.zl
d_zl_328 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zl_328 v0
  = case coe v0 of
      C_constructor_350 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.fc
d_fc_330 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fc_330 v0
  = case coe v0 of
      C_constructor_350 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.cl
d_cl_332 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cl_332 v0
  = case coe v0 of
      C_constructor_350 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.bx
d_bx_334 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_bx_334 v0
  = case coe v0 of
      C_constructor_350 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.nilA
d_nilA_336 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilA_336 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.nilL
d_nilL_338 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilL_338 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.nilO
d_nilO_340 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilO_340 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.consA
d_consA_342 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consA_342 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.consL
d_consL_344 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consL_344 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.consO
d_consO_346 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consO_346 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.ListRead.wy
d_wy_348 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wy_348 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.got
d_got_358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_got_358 ~v0 ~v1 v2 = du_got_358 v2
du_got_358 ::
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_got_358 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.Read.isV2
d_isV2_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isV2_364 ~v0 v1 = du_isV2_364 v1
du_isV2_364 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
du_isV2_364 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
                  -> case coe v3 of
                       2 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 erased
                       _ | coe geqInt (coe v3) (coe (2 :: Integer)) -> coe v1
                       1 -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Walk.Read.byW
d_byW_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_byW_374 ~v0 v1 v2 v3 = du_byW_374 v1 v2 v3
du_byW_374 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_byW_374 v0 v1 v2
  = if coe v1
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v2)))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Arm.Walk.Read.app1
d_app1_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_app1_388 ~v0 v1 = du_app1_388 v1
du_app1_388 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_app1_388 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'app_830 v3 v4
                  -> case coe v3 of
                       1 -> coe
                              du_byW_374 (coe v4)
                              (coe
                                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.du_wordy_990
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe (1 :: Integer))
                                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                 (coe v4))
                              erased
                       _ | coe geqInt (coe v3) (coe (1 :: Integer)) -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Walk.Read.listRead?
d_listRead'63'_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_ListRead_286
d_listRead'63'_408 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         du_got_358
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
            (coe v1) (coe v2) (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v4)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v5))
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v5)))
            (coe v6) (coe v7)
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 du_got_358
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                    (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v8))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                       (coe (2 :: Integer)))))
              (coe
                 (\ v9 ->
                    coe
                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                      (coe
                         du_isV2_364
                         (coe
                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                            (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v8))
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                               (coe (2 :: Integer)))))
                      (coe
                         (\ v10 ->
                            coe
                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                              (coe
                                 du_got_358
                                 (coe
                                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628
                                    (coe v0) (coe v1) (coe v2) (coe v3)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                       (coe v4)
                                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v5))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v5)))
                                    (coe v6) (coe v7)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                       (coe v2))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                       (coe
                                          MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                             (coe (0 :: Integer)))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                             (coe (1 :: Integer)))))))
                              (coe
                                 (\ v11 ->
                                    coe
                                      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                      (coe
                                         du_got_358
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                                            (coe v0)
                                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v11))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                               (coe (2 :: Integer)))))
                                      (coe
                                         (\ v12 ->
                                            coe
                                              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                              (coe
                                                 du_app1_388
                                                 (coe
                                                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                                                    (coe v0)
                                                    (coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                       (coe v11))
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                                       (coe (2 :: Integer)))))
                                              (coe
                                                 (\ v13 ->
                                                    coe
                                                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                      (coe
                                                         C_constructor_350
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v8))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v9))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v11))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v12))
                                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                            (coe v13)))))))))))))))
-- Once.LinCore.VCode.Arm.Walk.Read.∧-l
d_'8743''45'l_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_432 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.∧-r
d_'8743''45'r_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_440 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.t≢f
d_t'8802'f_446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_t'8802'f_446 ~v0 ~v1 ~v2 = du_t'8802'f_446
du_t'8802'f_446 :: AgdaAny
du_t'8802'f_446 = MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Walk.Read.wordy-calls
d_wordy'45'calls_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wordy'45'calls_454 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._.by
d_by_482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_by_482 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.stepOf-wordy
d_stepOf'45'wordy_546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stepOf'45'wordy_546 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.bind-eq
d_bind'45'eq_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  Maybe AgdaAny ->
  AgdaAny ->
  (AgdaAny -> Maybe AgdaAny) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bind'45'eq_622 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.rn-word
d_rn'45'word_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rn'45'word_628 = erased
-- Once.LinCore.VCode.Arm.Walk.Read.accum-read
d_accum'45'read_654 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_accum'45'read_654 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.bx
d_bx_672 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_bx_672 v0 = coe d_bx_334 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._._.cl
d_cl_674 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cl_674 v0 = coe d_cl_332 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._._.consA
d_consA_676 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consA_676 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.consL
d_consL_678 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consL_678 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.consO
d_consO_680 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consO_680 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.fc
d_fc_682 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fc_682 v0 = coe d_fc_330 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._._.fz
d_fz_684 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fz_684 v0 = coe d_fz_326 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._._.nilA
d_nilA_686 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilA_686 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.nilL
d_nilL_688 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilL_688 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.nilO
d_nilO_690 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilO_690 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.wy
d_wy_692 ::
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wy_692 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._._.zl
d_zl_694 ::
  T_ListRead_286 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zl_694 v0 = coe d_zl_328 (coe v0)
-- Once.LinCore.VCode.Arm.Walk.Read._.APC
d_APC_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_ListRead_286 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_APC_696 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 ~v9
  = du_APC_696 v0 v1 v2 v3 v4 v5 v7 v8
du_APC_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_APC_696 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v4)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v5))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 (coe v5)))
         (coe v6) (coe v7)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868 (coe v2))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
            (coe
               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                  (coe (0 :: Integer)))
               (coe
                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                  (coe (1 :: Integer))))))
      (coe
         (\ v8 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callL_1130
                 (coe v0) (coe v8)
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                    (coe (2 :: Integer))))
              (coe
                 (\ v9 ->
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Accumulate.d_callSV_1108
                      (coe v0) (coe v8)
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                         (coe (2 :: Integer)))))))
-- Once.LinCore.VCode.Arm.Walk.Read._.APn
d_APn_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_APn_706 = erased
-- Once.LinCore.VCode.Arm.Walk.Read._.APc
d_APc_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  T_ListRead_286 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_APc_722 = erased
