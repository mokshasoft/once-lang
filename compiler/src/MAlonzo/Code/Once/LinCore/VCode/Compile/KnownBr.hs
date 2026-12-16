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
d_body_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_body_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VBlock.params
d_params_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 -> [AgdaAny]
d_params_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.blocks
d_blocks_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_blocks_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.entry
d_entry_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_entry_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.frame
d_frame_248 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_frame_248 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.name
d_name_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.params
d_params_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> [AgdaAny]
d_params_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr._.VFun.retw
d_retw_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_retw_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0)
-- Once.LinCore.VCode.Compile.KnownBr.memN
d_memN_298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_298 ~v0 v1 v2 = du_memN_298 v1 v2
du_memN_298 :: Integer -> [Integer] -> Bool
du_memN_298 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe eqInt (coe v0) (coe v2)) (coe du_memN_298 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.Edge
d_Edge_308 a0 = ()
data T_Edge_308
  = C_ed_310 Integer (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
-- Once.LinCore.VCode.Compile.KnownBr.edgesC
d_edgesC_312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [T_Edge_308]
d_edgesC_312 ~v0 v1 = du_edgesC_312 v1
du_edgesC_312 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [T_Edge_308]
du_edgesC_312 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> coe du_edgesC_312 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                C_ed_310 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_ed_310 (coe v2)
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      C_ed_310 (coe v4)
                      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_ed_310 (coe v2)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      C_ed_310 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.Seen
d_Seen_334 a0 = ()
data T_Seen_334
  = C_none_336 |
    C_one_338 (Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) |
    C_many_340
-- Once.LinCore.VCode.Compile.KnownBr.eqF
d_eqF_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_eqF_342 ~v0 v1 v2 = du_eqF_342 v1 v2
du_eqF_342 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_eqF_342 v0 v1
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
d_seeS_356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Seen_334 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Seen_334
d_seeS_356 ~v0 v1 v2 = du_seeS_356 v1 v2
du_seeS_356 ::
  T_Seen_334 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Seen_334
du_seeS_356 v0 v1
  = case coe v0 of
      C_none_336 -> coe C_one_338 (coe v1)
      C_one_338 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_eqF_342 (coe v2) (coe v1)) (coe v0) (coe C_many_340)
      C_many_340 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.seeE
d_seeE_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> T_Seen_334 -> T_Edge_308 -> T_Seen_334
d_seeE_366 ~v0 v1 v2 v3 = du_seeE_366 v1 v2 v3
du_seeE_366 :: Integer -> T_Seen_334 -> T_Edge_308 -> T_Seen_334
du_seeE_366 v0 v1 v2
  = case coe v2 of
      C_ed_310 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v3) (coe v0)) (coe du_seeS_356 (coe v1) (coe v4))
             (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.factOf
d_factOf_376 ::
  T_Seen_334 -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_factOf_376 v0
  = case coe v0 of
      C_none_336 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_one_338 v1 -> coe v1
      C_many_340 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.entryF
d_entryF_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entryF_380 ~v0 v1 v2 = du_entryF_380 v1 v2
du_entryF_380 ::
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_entryF_380 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe du_memN_298 (coe v3) (coe v0))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v1)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.killF
d_killF_390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_killF_390 ~v0 v1 v2 = du_killF_390 v1 v2
du_killF_390 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_killF_390 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       du_memN_298 (coe v3)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_320
                          (coe v0)))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v1)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.decide
d_decide_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_decide_400 ~v0 v1 v2 v3 v4 v5 v6
  = du_decide_400 v1 v2 v3 v4 v5 v6
du_decide_400 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
du_decide_400 v0 v1 v2 v3 v4 v5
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
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 (coe v2) (coe v3))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 (coe v4)
                          (coe v5)))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 (coe v1) (coe v2)
                       (coe v3) (coe v4) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 (coe v1) (coe v2)
             (coe v3) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.kc
d_kc_426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_kc_426 ~v0 v1 v2 = du_kc_426 v1 v2
du_kc_426 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
du_kc_426 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 (coe v2)
             (coe du_kc_426 (coe du_killF_390 (coe v2) (coe v0)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v2 v3 v4 v5 v6
        -> coe
             du_decide_400 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.kbs
d_kbs_458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [T_Edge_308] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_kbs_458 ~v0 v1 v2 v3 = du_kbs_458 v1 v2 v3
du_kbs_458 ::
  [T_Edge_308] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
du_kbs_458 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_184 (coe v5)
                       (coe
                          du_kc_426
                          (coe
                             du_entryF_380 (coe v5)
                             (coe
                                d_factOf_376
                                (coe
                                   MAlonzo.Code.Data.List.Base.du_foldr_216
                                   (coe (\ v7 v8 -> coe du_seeE_366 (coe v1) (coe v8) (coe v7)))
                                   (coe C_none_336) (coe v0))))
                          (coe v6)))
                    (coe
                       du_kbs_458 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.KnownBr.knownF
d_knownF_478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
d_knownF_478 ~v0 v1 = du_knownF_478 v1
du_knownF_478 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188
du_knownF_478 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_216
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0))
      (coe
         du_kbs_458
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_edgesC_312
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
            (coe
               MAlonzo.Code.Data.List.Base.du_foldr_216
               (coe
                  (\ v1 ->
                     coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_edgesC_312
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v1)))))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0))
