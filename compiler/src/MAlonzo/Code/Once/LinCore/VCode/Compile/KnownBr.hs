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

module MAlonzo.Code.Once.LinCore.VCode.Compile.KnownBr where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.KnownBr._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.KnownBr._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.KnownBr._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.KnownBr._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.KnownBr._.VBlock.body
d_body_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VBlock.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.blocks
d_blocks_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.entry
d_entry_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.frame
d_frame_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.name
d_name_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.retw
d_retw_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr.memN
d_memN_310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_310 ~v0 v1 v2 = du_memN_310 v1 v2
du_memN_310 :: Integer -> [Integer] -> Bool
du_memN_310 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe eqInt (coe v0) (coe v2)) (coe du_memN_310 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.Edge
d_Edge_320 a0 = ()
data T_Edge_320
  = C_ed_322 Integer (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
-- Once.LinCore.VCode.Compile.KnownBr.edgesC
d_edgesC_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [T_Edge_320]
d_edgesC_324 ~v0 v1 = du_edgesC_324 v1
du_edgesC_324 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [T_Edge_320]
du_edgesC_324 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe du_edgesC_324 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                C_ed_322 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_ed_322 (coe v2)
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      C_ed_322 (coe v4)
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_ed_322 (coe v2)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      C_ed_322 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.Seen
d_Seen_346 a0 = ()
data T_Seen_346
  = C_none_348 |
    C_one_350 (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) |
    C_many_352
-- Once.LinCore.VCode.Compile.KnownBr.eqF
d_eqF_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_eqF_354 ~v0 v1 v2 = du_eqF_354 v1 v2
du_eqF_354 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_eqF_354 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v1 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                      -> case coe v5 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                             -> coe
                                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                  (coe eqInt (coe v3) (coe v6))
                                  (coe
                                     MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v4) (coe v7))
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v4))
                                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v7))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.seeS
d_seeS_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Seen_346 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Seen_346
d_seeS_368 ~v0 v1 v2 = du_seeS_368 v1 v2
du_seeS_368 ::
  T_Seen_346 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Seen_346
du_seeS_368 v0 v1
  = case coe v0 of
      C_none_348 -> coe C_one_350 (coe v1)
      C_one_350 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_eqF_354 (coe v2) (coe v1)) (coe v0) (coe C_many_352)
      C_many_352 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.seeE
d_seeE_378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> T_Seen_346 -> T_Edge_320 -> T_Seen_346
d_seeE_378 ~v0 v1 v2 v3 = du_seeE_378 v1 v2 v3
du_seeE_378 :: Integer -> T_Seen_346 -> T_Edge_320 -> T_Seen_346
du_seeE_378 v0 v1 v2
  = case coe v2 of
      C_ed_322 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v3) (coe v0)) (coe du_seeS_368 (coe v1) (coe v4))
             (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.factOf
d_factOf_388 ::
  T_Seen_346 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_factOf_388 v0
  = case coe v0 of
      C_none_348 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_one_350 v1 -> coe v1
      C_many_352 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.entryF
d_entryF_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entryF_392 ~v0 v1 v2 = du_entryF_392 v1 v2
du_entryF_392 ::
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entryF_392 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe du_memN_310 (coe v3) (coe v0))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v1)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.killF
d_killF_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_killF_402 ~v0 v1 v2 = du_killF_402 v1 v2
du_killF_402 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_killF_402 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       du_memN_310 (coe v3)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332
                          (coe v0)))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v1)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.decide
d_decide_412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_decide_412 ~v0 v1 v2 v3 v4 v5 v6
  = du_decide_412 v1 v2 v3 v4 v5 v6
du_decide_412 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_decide_412 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v7) (coe v1))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v8)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v2) (coe v3))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v4)
                          (coe v5)))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 (coe v1) (coe v2)
                       (coe v3) (coe v4) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 (coe v1) (coe v2)
             (coe v3) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.kc
d_kc_438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_kc_438 ~v0 v1 v2 = du_kc_438 v1 v2
du_kc_438 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_kc_438 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v2)
             (coe du_kc_438 (coe du_killF_402 (coe v2) (coe v0)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v2 v3 v4 v5 v6
        -> coe
             du_decide_412 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.kbs
d_kbs_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Edge_320] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_kbs_470 ~v0 v1 v2 v3 = du_kbs_470 v1 v2 v3
du_kbs_470 ::
  [T_Edge_320] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
du_kbs_470 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 (coe v5)
                       (coe
                          du_kc_438
                          (coe
                             du_entryF_392 (coe v5)
                             (coe
                                d_factOf_388
                                (coe
                                   MAlonzo.Code.Data.List.Base.du_foldr_216
                                   (coe (\ v7 v8 -> coe du_seeE_378 (coe v1) (coe v8) (coe v7)))
                                   (coe C_none_348) (coe v0))))
                          (coe v6)))
                    (coe
                       du_kbs_470 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.knownF
d_knownF_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_knownF_490 ~v0 v1 = du_knownF_490 v1
du_knownF_490 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_knownF_490 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0))
      (coe
         du_kbs_470
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_edgesC_324
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)))
            (coe
               MAlonzo.Code.Data.List.Base.du_foldr_216
               (coe
                  (\ v1 ->
                     coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_edgesC_324
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v1)))))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0))
