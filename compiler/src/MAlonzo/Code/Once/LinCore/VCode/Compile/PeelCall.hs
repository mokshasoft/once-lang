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

module MAlonzo.Code.Once.LinCore.VCode.Compile.PeelCall where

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
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.PeelCall._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.PeelCall._.VBlock.body
d_body_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VBlock.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.blocks
d_blocks_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.entry
d_entry_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.frame
d_frame_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.name
d_name_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.retw
d_retw_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall.mxL
d_mxL_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_mxL_322 ~v0 = du_mxL_322
du_mxL_322 :: [Integer] -> Integer
du_mxL_322
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.PeelCall.mxC
d_mxC_324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Integer
d_mxC_324 ~v0 v1 = du_mxC_324 v1
du_mxC_324 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Integer
du_mxC_324 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe
                du_mxL_322
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330
                   (coe v1)))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   du_mxL_322
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332
                      (coe v1)))
                (coe du_mxC_324 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe du_mxL_322 v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v1)
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe du_mxL_322 v3)
                (coe du_mxL_322 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe du_mxL_322 v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mxF
d_mxF_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_mxF_346 ~v0 v1 = du_mxF_346 v1
du_mxF_346 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
du_mxF_346 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         du_mxL_322
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_mxC_324
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_foldr_216
            (coe
               (\ v1 v2 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_mxL_322
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v1)))
                    (coe
                       MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                       (coe
                          du_mxC_324
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v1)))
                       (coe v2))))
            (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0))))
-- Once.LinCore.VCode.Compile.PeelCall.sucM
d_sucM_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer -> Maybe Integer
d_sucM_354 ~v0 v1 = du_sucM_354 v1
du_sucM_354 :: Maybe Integer -> Maybe Integer
du_sucM_354 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe addInt (coe (1 :: Integer)) (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.idx
d_idx_358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_idx_358 ~v0 v1 v2 = du_idx_358 v1 v2
du_idx_358 :: [Integer] -> Integer -> Maybe Integer
du_idx_358 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe du_sucM_354 (coe du_idx_358 (coe v3) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.nth
d_nth_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_nth_368 ~v0 v1 v2 = du_nth_368 v1 v2
du_nth_368 :: [Integer] -> Integer -> Maybe Integer
du_nth_368 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nth_368 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pureL
d_pureL_382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureL_382 ~v0 v1 = du_pureL_382 v1
du_pureL_382 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureL_382 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.PeelCall.consI
d_consI_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consI_406 ~v0 v1 v2 = du_consI_406 v1 v2
du_consI_406 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consI_406 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v3))
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.leafB
d_leafB_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_leafB_416 ~v0 v1 v2 = du_leafB_416 v1 v2
du_leafB_416 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_leafB_416 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v3 v4
           -> case coe v1 of
                _ | coe geqInt (coe v1) (coe (1 :: Integer)) ->
                    let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                    coe
                      (coe
                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                         (coe du_pureL_382 (coe v3))
                         (coe du_consI_406 (coe v3) (coe du_leafB_416 (coe v4) (coe v5)))
                         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.PeelCall.Peel
d_Peel_432 a0 = ()
data T_Peel_432
  = C_pl_466 Integer Bool [Integer] [Integer] [Integer]
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] [Integer]
             Integer
-- Once.LinCore.VCode.Compile.PeelCall.Peel.ix
d_ix_450 :: T_Peel_432 -> Integer
d_ix_450 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.zb
d_zb_452 :: T_Peel_432 -> Bool
d_zb_452 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.prm
d_prm_454 :: T_Peel_432 -> [Integer]
d_prm_454 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bps
d_bps_456 :: T_Peel_432 -> [Integer]
d_bps_456 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bas
d_bas_458 :: T_Peel_432 -> [Integer]
d_bas_458 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.body
d_body_460 ::
  T_Peel_432 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_body_460 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.res
d_res_462 :: T_Peel_432 -> [Integer]
d_res_462 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.mx
d_mx_464 :: T_Peel_432 -> Integer
d_mx_464 v0
  = case coe v0 of
      C_pl_466 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mkP
d_mkP_468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_432
d_mkP_468 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_mkP_468 v1 v2 v3 v4 v5 v6 v7
du_mkP_468 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_432
du_mkP_468 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_pl_466 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4) (coe v8)
                       (coe v9) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.sideP
d_sideP_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe T_Peel_432
d_sideP_498 ~v0 v1 v2 v3 v4 v5 v6 = du_sideP_498 v1 v2 v3 v4 v5 v6
du_sideP_498 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe T_Peel_432
du_sideP_498 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 v7 v8
               -> coe
                    du_mkP_468 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe du_leafB_416 (coe v8) (coe (4 :: Integer)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.orP
d_orP_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_Peel_432 -> Maybe T_Peel_432 -> Maybe T_Peel_432
d_orP_524 ~v0 v1 v2 = du_orP_524 v1 v2
du_orP_524 ::
  Maybe T_Peel_432 -> Maybe T_Peel_432 -> Maybe T_Peel_432
du_orP_524 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ixP
d_ixP_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe Integer -> Maybe T_Peel_432
d_ixP_532 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_ixP_532 v1 v2 v3 v4 v5 v6 v7
du_ixP_532 ::
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe Integer -> Maybe T_Peel_432
du_ixP_532 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_orP_524
             (coe
                du_sideP_498 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v0) (coe v1)
                (coe v2) (coe v4))
             (coe
                du_sideP_498 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0) (coe v1)
                (coe v3) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.brtP
d_brtP_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe T_Peel_432
d_brtP_560 ~v0 v1 v2 v3 v4 = du_brtP_560 v1 v2 v3 v4
du_brtP_560 ::
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe T_Peel_432
du_brtP_560 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v5 v6 v7 v8 v9
           -> coe
                du_ixP_532 (coe v0) (coe v2) (coe v7) (coe v9)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_676
                   (coe v1) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_676
                   (coe v1) (coe v8))
                (coe du_idx_358 (coe v0) (coe v5))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.PeelCall.selfC
d_selfC_586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Integer
d_selfC_586 ~v0 v1 v2 = du_selfC_586 v1 v2
du_selfC_586 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Integer
du_selfC_586 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v2 v3
        -> let v4 = coe du_selfC_586 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_220
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v5)))
                       (coe
                          addInt (coe (1 :: Integer)) (coe du_selfC_586 (coe v0) (coe v3)))
                       (coe du_selfC_586 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v2 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v2 v3 v4 v5 v6
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v2
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.selfF
d_selfF_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_selfF_628 ~v0 v1 v2 = du_selfF_628 v1 v2
du_selfF_628 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
du_selfF_628 v0 v1
  = coe
      addInt
      (coe
         du_selfC_586 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v2 ->
               addInt
                 (coe
                    du_selfC_586 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v2)))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
-- Once.LinCore.VCode.Compile.PeelCall.twice
d_twice_638 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Bool
d_twice_638 ~v0 v1 = du_twice_638 v1
du_twice_638 :: Integer -> Bool
du_twice_638 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         _ | coe geqInt (coe v0) (coe (2 :: Integer)) ->
             coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         1 -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.PeelCall.peelOf
d_peelOf_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Maybe T_Peel_432
d_peelOf_644 ~v0 v1 v2 = du_peelOf_644 v1 v2
du_peelOf_644 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Maybe T_Peel_432
du_peelOf_644 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_twice_638 (coe du_selfF_628 (coe v0) (coe v2)))
             (coe
                du_brtP_560
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2))
                (coe du_mxF_346 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v2)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.findF
d_findF_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_findF_652 ~v0 v1 v2 = du_findF_652 v1 v2
du_findF_652 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_findF_652 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_220
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findF_652 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.renM
d_renM_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Maybe Integer -> Integer
d_renM_662 ~v0 v1 v2 v3 = du_renM_662 v1 v2 v3
du_renM_662 :: Integer -> Integer -> Maybe Integer -> Integer
du_renM_662 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe addInt (coe v0) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.argAt
d_argAt_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Maybe Integer -> Maybe Integer
d_argAt_674 ~v0 v1 v2 = du_argAt_674 v1 v2
du_argAt_674 :: [Integer] -> Maybe Integer -> Maybe Integer
du_argAt_674 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_nth_368 (coe v0) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ren
d_ren_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
d_ren_682 ~v0 v1 v2 v3 v4 = du_ren_682 v1 v2 v3 v4
du_ren_682 ::
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
du_ren_682 v0 v1 v2 v3
  = coe
      du_renM_662 (coe v2) (coe v3)
      (coe du_argAt_674 (coe v1) (coe du_idx_358 (coe v0) (coe v3)))
-- Once.LinCore.VCode.Compile.PeelCall.pre
d_pre_692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_pre_692 ~v0 v1 v2 = du_pre_692 v1 v2
du_pre_692 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_pre_692 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v2)
             (coe du_pre_692 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St
d_St_702 a0 = ()
data T_St_702
  = C_st_716 Integer Integer
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
-- Once.LinCore.VCode.Compile.PeelCall.St.nx
d_nx_710 :: T_St_702 -> Integer
d_nx_710 v0
  = case coe v0 of
      C_st_716 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.n0
d_n0_712 :: T_St_702 -> Integer
d_n0_712 v0
  = case coe v0 of
      C_st_716 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.ex
d_ex_714 ::
  T_St_702 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_ex_714 v0
  = case coe v0 of
      C_st_716 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.keep
d_keep_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_keep_718 ~v0 v1 v2 v3 v4 = du_keep_718 v1 v2 v3 v4
du_keep_718 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_keep_718 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.siteA
d_siteA_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_702 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_Peel_432 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_siteA_730 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_siteA_730 v1 v2 v3 v4 v5 v6 v7
du_siteA_730 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_702 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  T_Peel_432 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_siteA_730 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v3 of
             C_st_716 v8 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_st_716
                       (coe
                          addInt (coe addInt (coe (1 :: Integer)) (coe d_mx_464 (coe v5)))
                          (coe v8))
                       (coe v9)
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 (coe v2)
                                (coe v4))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                                         (coe v1) (coe v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174
                                         (coe
                                            addInt
                                            (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                            (coe v9))
                                         (coe v2))))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                      (coe
                                         du_pre_692
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_zipWith_104
                                               (coe
                                                  (\ v11 v12 ->
                                                     coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                       (coe
                                                          du_ren_682 (coe d_prm_454 (coe v5))
                                                          (coe v1) (coe v8) (coe v11))
                                                       (coe
                                                          du_ren_682 (coe d_prm_454 (coe v5))
                                                          (coe v1) (coe v8) (coe v12))))
                                               (coe d_bps_456 (coe v5)) (coe d_bas_458 (coe v5)))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renI_360
                                                  (coe
                                                     du_ren_682 (coe d_prm_454 (coe v5)) (coe v1)
                                                     (coe v8)))
                                               (coe d_body_460 (coe v5))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174
                                            (coe
                                               addInt
                                               (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                               (coe v9))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  du_ren_682 (coe d_prm_454 (coe v5)) (coe v1)
                                                  (coe v8))
                                               (coe d_res_462 (coe v5))))))
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe d_zb_452 (coe v5))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 (coe v7)
                          (coe
                             addInt
                             (coe
                                addInt (coe (2 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             addInt
                             (coe
                                addInt (coe (1 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 (coe v7)
                          (coe
                             addInt
                             (coe
                                addInt (coe (1 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             addInt
                             (coe
                                addInt (coe (2 :: Integer))
                                (coe MAlonzo.Code.Data.List.Base.du_length_268 v10))
                             (coe v9))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.site
d_site_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_432 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_site_780 ~v0 v1 v2 v3 v4 v5 = du_site_780 v1 v2 v3 v4 v5
du_site_780 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_432 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_site_780 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          eqInt
                          (coe
                             MAlonzo.Code.Data.List.Base.du_length_268 (d_prm_454 (coe v5)))
                          (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_res_462 (coe v5)))
                             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bps_456 (coe v5)))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bas_458 (coe v5))))))
                    (coe
                       du_siteA_730 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v5)
                       (coe du_nth_368 (coe v1) (coe d_ix_450 (coe v5))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                             (coe v1) (coe v2))
                          (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_keep_718 (coe v0) (coe v1) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consC
d_consC_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consC_802 ~v0 v1 v2 = du_consC_802 v1 v2
du_consC_802 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consC_802 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v0)
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pc
d_pc_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  T_St_702 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pc_810 ~v0 v1 v2 v3 = du_pc_810 v1 v2 v3
du_pc_810 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  T_St_702 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pc_810 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v3 v4
        -> let v5
                 = coe
                     du_consC_802 (coe v3) (coe du_pc_810 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v6 v7 v8
                  -> coe
                       du_site_780 (coe v6) (coe v7) (coe v8)
                       (coe du_pc_810 (coe v0) (coe v1) (coe v4))
                       (coe du_peelOf_644 (coe v6) (coe du_findF_652 (coe v0) (coe v6)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consB
d_consB_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_864 ~v0 v1 v2 = du_consB_864 v1 v2
du_consB_864 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_864 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbs
d_pbs_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  T_St_702 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbs_872 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 v6 v7
               -> coe
                    d_pbsK_874 (coe v0) (coe v1) (coe v6)
                    (coe du_pc_810 (coe v1) (coe v2) (coe v7)) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbsK
d_pbsK_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbsK_874 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_864
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 (coe v2)
                (coe v6))
             (coe d_pbs_872 (coe v0) (coe v1) (coe v5) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.finF
d_finF_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_finF_900 ~v0 v1 v2 v3 = du_finF_900 v1 v2 v3
du_finF_900 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_finF_900 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                (coe d_ex_714 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.entF
d_entF_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_entF_910 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             du_finF_900 (coe v2) (coe v5)
             (coe
                d_pbs_872 (coe v0) (coe v1) (coe v4)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.peelF
d_peelF_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_peelF_920 v0 v1 v2
  = coe
      d_entF_910 (coe v0) (coe v1) (coe v2)
      (coe
         du_pc_810 (coe v1)
         (coe
            C_st_716
            (coe addInt (coe (1 :: Integer)) (coe du_mxF_346 (coe v2)))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v2)))
