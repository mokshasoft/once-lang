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
d_body_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_body_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VBlock.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.blocks
d_blocks_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_blocks_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.entry
d_entry_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_entry_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.frame
d_frame_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_frame_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.name
d_name_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.params
d_params_262 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> [AgdaAny]
d_params_262 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall._.VFun.retw
d_retw_264 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_retw_264 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0)
-- Once.LinCore.VCode.Compile.PeelCall.mxL
d_mxL_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_mxL_330 ~v0 = du_mxL_330
du_mxL_330 :: [Integer] -> Integer
du_mxL_330
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.PeelCall.mxC
d_mxC_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Integer
d_mxC_332 ~v0 v1 = du_mxC_332 v1
du_mxC_332 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Integer
du_mxC_332 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v1 v2
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe
                du_mxL_330
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_338
                   (coe v1)))
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   du_mxL_330
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_340
                      (coe v1)))
                (coe du_mxC_332 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v1 v2
        -> coe du_mxL_330 v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v1)
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe du_mxL_330 v3)
                (coe du_mxL_330 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v1
        -> coe du_mxL_330 v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mxF
d_mxF_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_mxF_354 ~v0 v1 = du_mxF_354 v1
du_mxF_354 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
du_mxF_354 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         du_mxL_330
         (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0)))
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_mxC_332
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_foldr_216
            (coe
               (\ v1 v2 ->
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_mxL_330
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_206 (coe v1)))
                    (coe
                       MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                       (coe
                          du_mxC_332
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v1)))
                       (coe v2))))
            (coe (0 :: Integer))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v0))))
-- Once.LinCore.VCode.Compile.PeelCall.sucM
d_sucM_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Integer -> Maybe Integer
d_sucM_362 ~v0 v1 = du_sucM_362 v1
du_sucM_362 :: Maybe Integer -> Maybe Integer
du_sucM_362 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe addInt (coe (1 :: Integer)) (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.idx
d_idx_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_idx_366 ~v0 v1 v2 = du_idx_366 v1 v2
du_idx_366 :: [Integer] -> Integer -> Maybe Integer
du_idx_366 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v2) (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe (0 :: Integer)))
             (coe du_sucM_362 (coe du_idx_366 (coe v3) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.nth
d_nth_376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Maybe Integer
d_nth_376 ~v0 v1 v2 = du_nth_376 v1 v2
du_nth_376 :: [Integer] -> Integer -> Maybe Integer
du_nth_376 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_nth_376 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pureL
d_pureL_390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureL_390 ~v0 v1 = du_pureL_390 v1
du_pureL_390 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureL_390 v0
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
d_consI_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consI_414 ~v0 v1 v2 = du_consI_414 v1 v2
du_consI_414 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consI_414 v0 v1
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
d_leafB_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_leafB_424 ~v0 v1 v2 = du_leafB_424 v1 v2
du_leafB_424 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_leafB_424 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v3 v4
           -> case coe v1 of
                _ | coe geqInt (coe v1) (coe (1 :: Integer)) ->
                    let v5 = subInt (coe v1) (coe (1 :: Integer)) in
                    coe
                      (coe
                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                         (coe du_pureL_390 (coe v3))
                         (coe du_consI_414 (coe v3) (coe du_leafB_424 (coe v4) (coe v5)))
                         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                _ -> coe v2
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.PeelCall.Peel
d_Peel_440 a0 = ()
data T_Peel_440
  = C_pl_474 Integer Bool [Integer] [Integer] [Integer]
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] [Integer]
             Integer
-- Once.LinCore.VCode.Compile.PeelCall.Peel.ix
d_ix_458 :: T_Peel_440 -> Integer
d_ix_458 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.zb
d_zb_460 :: T_Peel_440 -> Bool
d_zb_460 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.prm
d_prm_462 :: T_Peel_440 -> [Integer]
d_prm_462 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bps
d_bps_464 :: T_Peel_440 -> [Integer]
d_bps_464 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.bas
d_bas_466 :: T_Peel_440 -> [Integer]
d_bas_466 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.body
d_body_468 ::
  T_Peel_440 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_body_468 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.res
d_res_470 :: T_Peel_440 -> [Integer]
d_res_470 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.Peel.mx
d_mx_472 :: T_Peel_440 -> Integer
d_mx_472 v0
  = case coe v0 of
      C_pl_474 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.mkP
d_mkP_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_440
d_mkP_476 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_mkP_476 v1 v2 v3 v4 v5 v6 v7
du_mkP_476 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Maybe T_Peel_440
du_mkP_476 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       C_pl_474 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4) (coe v8)
                       (coe v9) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.sideP
d_sideP_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe T_Peel_440
d_sideP_506 ~v0 v1 v2 v3 v4 v5 v6 = du_sideP_506 v1 v2 v3 v4 v5 v6
du_sideP_506 ::
  Integer ->
  Bool ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe T_Peel_440
du_sideP_506 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210 v7 v8
               -> coe
                    du_mkP_476 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe du_leafB_424 (coe v8) (coe (4 :: Integer)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.orP
d_orP_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe T_Peel_440 -> Maybe T_Peel_440 -> Maybe T_Peel_440
d_orP_532 ~v0 v1 v2 = du_orP_532 v1 v2
du_orP_532 ::
  Maybe T_Peel_440 -> Maybe T_Peel_440 -> Maybe T_Peel_440
du_orP_532 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ixP
d_ixP_540 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe Integer -> Maybe T_Peel_440
d_ixP_540 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_ixP_540 v1 v2 v3 v4 v5 v6 v7
du_ixP_540 ::
  [Integer] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  Maybe Integer -> Maybe T_Peel_440
du_ixP_540 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_orP_532
             (coe
                du_sideP_506 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v0) (coe v1)
                (coe v2) (coe v4))
             (coe
                du_sideP_506 (coe v7)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0) (coe v1)
                (coe v3) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.brtP
d_brtP_568 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe T_Peel_440
d_brtP_568 ~v0 v1 v2 v3 v4 = du_brtP_568 v1 v2 v3 v4
du_brtP_568 ::
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  Maybe T_Peel_440
du_brtP_568 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v5 v6 v7 v8 v9
           -> coe
                du_ixP_540 (coe v0) (coe v2) (coe v7) (coe v9)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_692
                   (coe v1) (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_692
                   (coe v1) (coe v8))
                (coe du_idx_366 (coe v0) (coe v5))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.PeelCall.selfC
d_selfC_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Integer
d_selfC_594 ~v0 v1 v2 = du_selfC_594 v1 v2
du_selfC_594 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 -> Integer
du_selfC_594 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v2 v3
        -> let v4 = coe du_selfC_594 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_224
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v5)))
                       (coe
                          addInt (coe (1 :: Integer)) (coe du_selfC_594 (coe v0) (coe v3)))
                       (coe du_selfC_594 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v2 v3
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v2 v3 v4 v5 v6
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v2
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.selfF
d_selfF_636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
d_selfF_636 ~v0 v1 v2 = du_selfF_636 v1 v2
du_selfF_636 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 -> Integer
du_selfF_636 v0 v1
  = coe
      addInt
      (coe
         du_selfC_594 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v2 ->
               addInt
                 (coe
                    du_selfC_594 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_208 (coe v2)))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v1)))
-- Once.LinCore.VCode.Compile.PeelCall.twice
d_twice_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> Integer -> Bool
d_twice_646 ~v0 v1 = du_twice_646 v1
du_twice_646 :: Integer -> Bool
du_twice_646 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         _ | coe geqInt (coe v0) (coe (2 :: Integer)) ->
             coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         1 -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.PeelCall.peelOf
d_peelOf_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Maybe T_Peel_440
d_peelOf_652 ~v0 v1 v2 = du_peelOf_652 v1 v2
du_peelOf_652 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  Maybe T_Peel_440
du_peelOf_652 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_twice_646 (coe du_selfF_636 (coe v0) (coe v2)))
             (coe
                du_brtP_568
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2))
                (coe du_mxF_354 (coe v2))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v2)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.findF
d_findF_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_findF_660 ~v0 v1 v2 = du_findF_660 v1 v2
du_findF_660 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_findF_660 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_224
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findF_660 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.renM
d_renM_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Maybe Integer -> Integer
d_renM_670 ~v0 v1 v2 v3 = du_renM_670 v1 v2 v3
du_renM_670 :: Integer -> Integer -> Maybe Integer -> Integer
du_renM_670 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe addInt (coe v0) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.argAt
d_argAt_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Maybe Integer -> Maybe Integer
d_argAt_682 ~v0 v1 v2 = du_argAt_682 v1 v2
du_argAt_682 :: [Integer] -> Maybe Integer -> Maybe Integer
du_argAt_682 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_nth_376 (coe v0) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.ren
d_ren_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
d_ren_690 ~v0 v1 v2 v3 v4 = du_ren_690 v1 v2 v3 v4
du_ren_690 ::
  [Integer] -> [Integer] -> Integer -> Integer -> Integer
du_ren_690 v0 v1 v2 v3
  = coe
      du_renM_670 (coe v2) (coe v3)
      (coe du_argAt_682 (coe v1) (coe du_idx_366 (coe v0) (coe v3)))
-- Once.LinCore.VCode.Compile.PeelCall.pre
d_pre_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
d_pre_700 ~v0 v1 v2 = du_pre_700 v1 v2
du_pre_700 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174
du_pre_700 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v2)
             (coe du_pre_700 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St
d_St_710 a0 = ()
data T_St_710
  = C_st_724 Integer Integer
             [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
-- Once.LinCore.VCode.Compile.PeelCall.St.nx
d_nx_718 :: T_St_710 -> Integer
d_nx_718 v0
  = case coe v0 of
      C_st_724 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.n0
d_n0_720 :: T_St_710 -> Integer
d_n0_720 v0
  = case coe v0 of
      C_st_724 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.St.ex
d_ex_722 ::
  T_St_710 -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198]
d_ex_722 v0
  = case coe v0 of
      C_st_724 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.keep
d_keep_726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_keep_726 ~v0 v1 v2 v3 v4 = du_keep_726 v1 v2 v3 v4
du_keep_726 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_keep_726 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.siteA
d_siteA_738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_710 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_Peel_440 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_siteA_738 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_siteA_738 v1 v2 v3 v4 v5 v6 v7
du_siteA_738 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  T_St_710 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  T_Peel_440 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_siteA_738 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v3 of
             C_st_724 v8 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_st_724
                       (coe
                          addInt (coe addInt (coe (1 :: Integer)) (coe d_mx_472 (coe v5)))
                          (coe v8))
                       (coe v9)
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v10)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210 (coe v2)
                                (coe v4))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                                         (coe v1) (coe v2))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182
                                         (coe
                                            addInt
                                            (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                            (coe v9))
                                         (coe v2))))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                      (coe
                                         du_pre_700
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_zipWith_104
                                               (coe
                                                  (\ v11 v12 ->
                                                     coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
                                                       (coe
                                                          du_ren_690 (coe d_prm_462 (coe v5))
                                                          (coe v1) (coe v8) (coe v11))
                                                       (coe
                                                          du_ren_690 (coe d_prm_462 (coe v5))
                                                          (coe v1) (coe v8) (coe v12))))
                                               (coe d_bps_464 (coe v5)) (coe d_bas_466 (coe v5)))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_renI_368
                                                  (coe
                                                     du_ren_690 (coe d_prm_462 (coe v5)) (coe v1)
                                                     (coe v8)))
                                               (coe d_body_468 (coe v5))))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182
                                            (coe
                                               addInt
                                               (coe MAlonzo.Code.Data.List.Base.du_length_268 v10)
                                               (coe v9))
                                            (coe
                                               MAlonzo.Code.Data.List.Base.du_map_22
                                               (coe
                                                  du_ren_690 (coe d_prm_462 (coe v5)) (coe v1)
                                                  (coe v8))
                                               (coe d_res_470 (coe v5))))))
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe d_zb_460 (coe v5))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 (coe v7)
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
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 (coe v7)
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
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                   (coe v1) (coe v2))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.site
d_site_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_440 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_site_788 ~v0 v1 v2 v3 v4 v5 = du_site_788 v1 v2 v3 v4 v5
du_site_788 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe T_Peel_440 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_site_788 v0 v1 v2 v3 v4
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
                             MAlonzo.Code.Data.List.Base.du_length_268 (d_prm_462 (coe v5)))
                          (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_res_470 (coe v5)))
                             (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
                          (coe
                             eqInt
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bps_464 (coe v5)))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268 (d_bas_466 (coe v5))))))
                    (coe
                       du_siteA_738 (coe v0) (coe v1) (coe v2) (coe v6) (coe v7) (coe v5)
                       (coe du_nth_376 (coe v1) (coe d_ix_458 (coe v5))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v0)
                             (coe v1) (coe v2))
                          (coe v7)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_keep_726 (coe v0) (coe v1) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consC
d_consC_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consC_810 ~v0 v1 v2 = du_consC_810 v1 v2
du_consC_810 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consC_810 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 (coe v0)
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pc
d_pc_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  T_St_710 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pc_818 ~v0 v1 v2 v3 = du_pc_818 v1 v2 v3
du_pc_818 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  T_St_710 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pc_818 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__178 v3 v4
        -> let v5
                 = coe
                     du_consC_810 (coe v3) (coe du_pc_818 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v6 v7 v8
                  -> coe
                       du_site_788 (coe v6) (coe v7) (coe v8)
                       (coe du_pc_818 (coe v0) (coe v1) (coe v4))
                       (coe du_peelOf_652 (coe v6) (coe du_findF_660 (coe v0) (coe v6)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_182 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_190 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_192 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_194
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.consB
d_consB_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_872 ~v0 v1 v2 = du_consB_872 v1 v2
du_consB_872 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_872 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbs
d_pbs_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  T_St_710 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbs_880 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210 v6 v7
               -> coe
                    d_pbsK_882 (coe v0) (coe v1) (coe v6)
                    (coe du_pc_818 (coe v1) (coe v2) (coe v7)) (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.pbsK
d_pbsK_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_198] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pbsK_882 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_872
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_210 (coe v2)
                (coe v6))
             (coe d_pbs_880 (coe v0) (coe v1) (coe v5) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.finF
d_finF_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_finF_908 ~v0 v1 v2 v3 = du_finF_908 v1 v2 v3
du_finF_908 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_174 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
du_finF_908 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_242
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_230 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_232 (coe v0))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_234 (coe v0))
             (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                (coe d_ex_722 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_240 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.entF
d_entF_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_entF_918 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> coe
             du_finF_908 (coe v2) (coe v5)
             (coe
                d_pbs_880 (coe v0) (coe v1) (coe v4)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.PeelCall.peelF
d_peelF_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_214
d_peelF_928 v0 v1 v2
  = coe
      d_entF_918 (coe v0) (coe v1) (coe v2)
      (coe
         du_pc_818 (coe v1)
         (coe
            C_st_724
            (coe addInt (coe (1 :: Integer)) (coe du_mxF_354 (coe v2)))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_238 (coe v2)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_236 (coe v2)))
